#!/bin/bash
# The whole map: readers + second check + reconcile -> derived names -> file names.   usage: remap.sh
# The map is built in a directory of its own, data/.remap.XXXXXXXX, which the steps get as REMAP_STAGE (tool/stage.py).
# data/map-new.pkl, the one file the regeneration reads (regen.sh takes its copy of it), is replaced in a single step
# and only after every step has succeeded: a step that fails leaves the map that was there, whole. The finished map
# holds the layout of the files and the tables the name tables are written from, so that this one file is the whole
# result. The other files (decisions.tsv, derived-names.tsv, layout3.pkl, layout4.pkl, issues.pkl) are put beside it
# for the tools of the review passes; no step of the regeneration reads them.
set -euo pipefail
[ $# -eq 0 ] || { echo "usage: remap.sh" >&2; exit 1; }
W=/home/claude/grh/levent/rename2
for part in "$W/data" "$W/logs"; do { [ -d "$part" ] && [ ! -L "$part" ]; } || { echo "refused: $part is missing or is a symbolic link" >&2; exit 1; }; done
S=$(mktemp -d "$W/data/.remap.XXXXXXXX")
trap 'rm -rf "$S"' EXIT
export REMAP_STAGE="$S"
step() {       # step <log name> <program> [arguments]: one step, its output in a file of its own that is then moved into logs/
  local log=$1 st=0; shift
  python3 "$@" > "$S/$log" 2>&1 || st=$?
  mv -fT "$S/$log" "$W/logs/$log"
  [ "$st" -eq 0 ] || { echo "FAILED: $log (status $st); data/map-new.pkl is unchanged" >&2; tail -3 "$W/logs/$log" >&2; exit 1; }
}
step merge-pass1.log "$W/tool/merge2.py" --no-derived --quiet
step derive.log "$W/tool/derive.py"
step merge.log "$W/tool/merge2.py"
step layout3.log "$W/tool/layout3.py"
step layout4.log "$W/tool/layout4.py"
OUT="decisions.tsv derived-names.tsv issues.pkl layout3.pkl layout4.pkl map-new.pkl"       # the map last
for f in $OUT; do { [ -f "$S/$f" ] && [ ! -L "$S/$f" ] && [ -s "$S/$f" ]; } || { echo "FAILED: $f was not written; data/map-new.pkl is unchanged" >&2; exit 1; }; done
for f in $OUT; do mv -fT "$S/$f" "$W/data/$f"; done
grep -E "^second check|^packets merged|^issues|^confidence" "$W/logs/merge.log" | cut -c1-400
head -1 "$W/logs/derive.log" | cut -c1-200; head -1 "$W/logs/layout3.log" | cut -c1-200
