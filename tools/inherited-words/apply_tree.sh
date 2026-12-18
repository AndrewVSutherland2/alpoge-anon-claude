#!/bin/bash
# usage: apply_tree.sh <tag> <repository work tree>   copies the regenerated sources of trees/<tag> into projects/*/src
# The copy removes files that the tree does not have, so both ends are checked before anything is copied:
# - the tree: regen.sh marked it complete, seal_tree.py sealed it, and it still has exactly the files of its manifest,
#   each with its hash (seal_tree.py --verify), so one file removed from the tree is enough to stop here;
# - where each project goes: the work tree's tools/projects.tsv is byte for byte the table the tree was regenerated
#   and sealed with, it lists 15 projects, and each destination is that project by its own lakefile (project-01 goes
#   only to a directory whose lakefile.toml begins `name = "project01"`), so two destinations exchanged in the table,
#   or two directories exchanged on disk, stop here too. No destination, and nothing on the way to it or inside it,
#   may be a symbolic link, and each must resolve to projects/<directory>/src of the work tree: the copy follows a
#   linked destination and would remove files somewhere else.
# The lock of the tag is taken, shared, before the tree is verified and held until the copy is done: regen.sh, the patch
# steps and the sealing take it exclusively, so the tree that is copied is the tree that was verified. The work tree
# has a lock too (on its directory projects/ itself, so nothing is added to the checkout), taken exclusively for the
# same time: two copies into one work tree, of two different regenerations, do not run side by side and leave it with
# projects of both; gen_names2.py, which writes the tables there, takes the same lock.
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: apply_tree.sh <tag> <repository work tree>" >&2; exit 1; }
W=/home/claude/grh/levent/rename2; TAG=$1; WT=$2
case "$TAG" in ''|-*|*[!A-Za-z0-9_-]*) echo "refused: the tag must be letters, digits, - or _, and not begin with -" >&2; exit 1;; esac
LOCK="$W/trees/.lock.$TAG"
{ [ -d "$W/trees" ] && [ ! -L "$W/trees" ] && [ ! -L "$LOCK" ]; } || { echo "refused: $W/trees is missing or a symbolic link, or $LOCK is one" >&2; exit 1; }
exec 9>>"$LOCK"
flock -n -s 9 || { echo "refused: trees/$TAG is in use by another step (one that is writing it); nothing was copied" >&2; exit 1; }
{ [ -d "$WT/projects" ] && [ ! -L "$WT" ] && [ ! -L "$WT/projects" ]; } || { echo "refused: $WT/projects is missing or a symbolic link" >&2; exit 1; }
exec 8< "$WT/projects"
flock -n -x 8 || { echo "refused: the work tree $WT is in use by another step that writes it; nothing was copied" >&2; exit 1; }
SEALED_WITH=/home/claude/alpoge-lean-readable/tools/projects.tsv          # what common.py reads as PD
python3 "$W/tool/seal_tree.py" "$TAG" --verify
# the table of projects was sealed with the tree (its hash is in the manifest): the work tree's table must be that table,
# by the recorded hash and not only by comparison with another file that could have been changed along with it
SEALED_HASH=$(python3 "$W/tool/seal_tree.py" "$TAG" --verify --print-table-hash)
[ "$(sha256sum < "$WT/tools/projects.tsv" | cut -d' ' -f1)" = "$SEALED_HASH" ] || { echo "refused: $WT/tools/projects.tsv is not the table the tree was sealed with" >&2; exit 1; }
cmp -s "$WT/tools/projects.tsv" "$SEALED_WITH" || { echo "refused: $WT/tools/projects.tsv differs from the table the scripts read" >&2; exit 1; }
n=0
while IFS=$'\t' read -r p dir; do
  [ -n "$p" ] || continue
  [ -d "$WT/projects/$dir/src" ] || { echo "refused: no $WT/projects/$dir/src" >&2; exit 1; }
  [ -d "$W/trees/$TAG/$p" ] || { echo "refused: no trees/$TAG/$p" >&2; exit 1; }
  dst="$WT/projects/$dir/src"
  for part in "$WT/projects" "$WT/projects/$dir" "$dst"; do
    [ ! -L "$part" ] || { echo "refused: $part is a symbolic link" >&2; exit 1; }
  done
  [ "$(realpath "$dst")" = "$(realpath "$WT")/projects/$dir/src" ] || { echo "refused: $dst does not resolve inside its project" >&2; exit 1; }
  # an assignment of its own, so that a failure of find (a directory it cannot read) stops the script instead of
  # passing for "no link found"; find is not cut short, so that it looks at the whole destination
  links=$(find "$dst" -type l -print)
  [ -z "$links" ] || { echo "refused: $dst contains a symbolic link" >&2; exit 1; }
  want="name = \"${p//-/}\""
  [ "$(head -n 1 "$WT/projects/$dir/lakefile.toml" 2>/dev/null)" = "$want" ] || { echo "refused: $WT/projects/$dir is not $p (its lakefile does not begin with: $want)" >&2; exit 1; }
  n=$((n+1))
done < "$SEALED_WITH"
[ "$n" -eq 15 ] || { echo "refused: $n projects listed, not 15" >&2; exit 1; }
while IFS=$'\t' read -r p dir; do
  [ -n "$p" ] || continue
  rsync -a --delete --checksum "$W/trees/$TAG/$p/" "$WT/projects/$dir/src/"
done < "$SEALED_WITH"
echo applied $TAG
