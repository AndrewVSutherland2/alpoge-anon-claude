#!/bin/bash
# usage: regen.sh <tag> [--record]   regenerate all 15 projects from the tree before the final renaming with data/map-new.pkl
# Stops at the first project that fails, with status 1. trees/<tag>/.complete is written only when every project has
# been regenerated, and apply_tree.sh refuses a tree without it: an incomplete tree is never copied over the sources.
set -euo pipefail
W=/home/claude/grh/levent/rename2; TAG=$1; shift
mkdir -p "$W/trees/$TAG" "$W/logs/tool-$TAG" "$W/data/localscan"
rm -f "$W/trees/$TAG/.complete"
n=0
for p in $(cut -f1 /home/claude/alpoge-lean-readable/tools/projects.tsv); do
  rm -rf "$W/trees/$TAG/$p"; log="$W/logs/tool-$TAG/$p.log"
  if ! python3 "$W/tool/run_project.py" "$p" "$W/data/map-new.pkl" "$W/trees/$TAG/$p" --verbose "$@" --dumplog "$W/data/localscan/$TAG-$p.pkl" > "$log" 2>&1; then
    echo "FAILED: $p (see $log); nothing is marked complete" >&2; tail -3 "$log" >&2; exit 1
  fi
  [ -n "$(find "$W/trees/$TAG/$p" -name '*.lean' -print -quit)" ] || { echo "FAILED: $p wrote no Lean file" >&2; exit 1; }
  head -2 "$log" | cut -c1-300; n=$((n+1))
done
[ "$n" -eq 15 ] || { echo "FAILED: $n projects regenerated, not 15" >&2; exit 1; }
date -u +"%Y-%m-%dT%H:%M:%SZ $n projects" > "$W/trees/$TAG/.complete"
echo regenerated $TAG
