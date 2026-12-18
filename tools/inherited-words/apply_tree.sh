#!/bin/bash
# usage: apply_tree.sh <tag> <repository work tree>   copies the regenerated sources of trees/<tag> into projects/*/src
# The copy removes files that the tree does not have, so the tree must be whole: it is refused unless regen.sh marked
# it complete and every project of tools/projects.tsv is there with Lean files. Nothing is copied before all are checked.
set -euo pipefail
W=/home/claude/grh/levent/rename2; TAG=$1; WT=$2
[ -f "$W/trees/$TAG/.complete" ] || { echo "refused: trees/$TAG is not marked complete by regen.sh" >&2; exit 1; }
n=0
while IFS=$'\t' read -r p dir; do
  [ -n "$p" ] || continue
  [ -d "$WT/projects/$dir/src" ] || { echo "refused: no $WT/projects/$dir/src" >&2; exit 1; }
  [ -n "$(find "$W/trees/$TAG/$p" -name '*.lean' -print -quit 2>/dev/null)" ] || { echo "refused: trees/$TAG/$p has no Lean file" >&2; exit 1; }
  n=$((n+1))
done < "$WT/tools/projects.tsv"
[ "$n" -eq 15 ] || { echo "refused: $n projects listed, not 15" >&2; exit 1; }
while IFS=$'\t' read -r p dir; do
  [ -n "$p" ] || continue
  rsync -a --delete --checksum "$W/trees/$TAG/$p/" "$WT/projects/$dir/src/"
done < "$WT/tools/projects.tsv"
echo applied $TAG
