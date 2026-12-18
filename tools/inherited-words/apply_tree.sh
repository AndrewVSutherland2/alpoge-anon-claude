#!/bin/bash
# usage: apply_tree.sh <tag> <repository work tree>   copies the regenerated sources of trees/<tag> into projects/*/src
# The copy removes files that the tree does not have, so both ends are checked before anything is copied:
# - the tree: regen.sh marked it complete, seal_tree.py sealed it, and it still has exactly the files of its manifest,
#   each with its hash (seal_tree.py --verify), so one file removed from the tree is enough to stop here;
# - where each project goes: the work tree's tools/projects.tsv is byte for byte the table the tree was regenerated
#   and sealed with, it lists 15 projects, and each destination is that project by its own lakefile (project-01 goes
#   only to a directory whose lakefile.toml begins `name = "project01"`), so two destinations exchanged in the table,
#   or two directories exchanged on disk, stop here too.
set -euo pipefail
W=/home/claude/grh/levent/rename2; TAG=$1; WT=$2
SEALED_WITH=/home/claude/alpoge-lean-readable/tools/projects.tsv          # what common.py reads as PD
python3 "$W/tool/seal_tree.py" "$TAG" --verify
cmp -s "$WT/tools/projects.tsv" "$SEALED_WITH" || { echo "refused: $WT/tools/projects.tsv is not the table the tree was sealed with" >&2; exit 1; }
n=0
while IFS=$'\t' read -r p dir; do
  [ -n "$p" ] || continue
  [ -d "$WT/projects/$dir/src" ] || { echo "refused: no $WT/projects/$dir/src" >&2; exit 1; }
  [ -d "$W/trees/$TAG/$p" ] || { echo "refused: no trees/$TAG/$p" >&2; exit 1; }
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
