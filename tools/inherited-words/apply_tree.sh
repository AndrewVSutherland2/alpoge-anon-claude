#!/bin/bash
# usage: apply_tree.sh <tag> <repository work tree>   copies the regenerated sources of trees/<tag> into projects/*/src
# The copy removes files that the tree does not have, so the tree must be whole. It is refused unless regen.sh marked
# the tree complete, seal_tree.py sealed it, and it still has exactly the files of its manifest, each with its hash
# (seal_tree.py --verify): one file removed from the tree is enough to stop here. Nothing is copied before all of
# this has been checked for all 15 projects.
set -euo pipefail
W=/home/claude/grh/levent/rename2; TAG=$1; WT=$2
python3 "$W/tool/seal_tree.py" "$TAG" --verify
n=0
while IFS=$'\t' read -r p dir; do
  [ -n "$p" ] || continue
  [ -d "$WT/projects/$dir/src" ] || { echo "refused: no $WT/projects/$dir/src" >&2; exit 1; }
  [ -d "$W/trees/$TAG/$p" ] || { echo "refused: no trees/$TAG/$p" >&2; exit 1; }
  n=$((n+1))
done < "$WT/tools/projects.tsv"
[ "$n" -eq 15 ] || { echo "refused: $n projects listed, not 15" >&2; exit 1; }
while IFS=$'\t' read -r p dir; do
  [ -n "$p" ] || continue
  rsync -a --delete --checksum "$W/trees/$TAG/$p/" "$WT/projects/$dir/src/"
done < "$WT/tools/projects.tsv"
echo applied $TAG
