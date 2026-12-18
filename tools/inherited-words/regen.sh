#!/bin/bash
# usage: regen.sh <tag> [--record]   regenerate all 15 projects from the tree before the final renaming with data/map-new.pkl
set -u
W=/home/claude/grh/levent/rename2; TAG=$1; shift
mkdir -p $W/trees/$TAG $W/logs/tool-$TAG
for p in $(cut -f1 /home/claude/alpoge-lean-readable/tools/projects.tsv); do
  rm -rf $W/trees/$TAG/$p
  python3 $W/tool/run_project.py $p $W/data/map-new.pkl $W/trees/$TAG/$p --verbose "$@" --dumplog $W/data/localscan/$TAG-$p.pkl > $W/logs/tool-$TAG/$p.log 2>&1
  head -2 $W/logs/tool-$TAG/$p.log | cut -c1-300
done
echo regenerated $TAG
