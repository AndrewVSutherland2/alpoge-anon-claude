#!/bin/bash
# usage: apply_tree.sh <tag> <repository work tree>   copies the regenerated sources of trees/<tag> into projects/*/src
set -eu
W=/home/claude/grh/levent/rename2; TAG=$1; WT=$2
while IFS=$'\t' read -r p dir; do
  rsync -a --delete --checksum $W/trees/$TAG/$p/ $WT/projects/$dir/src/
done < $WT/tools/projects.tsv
echo applied $TAG
