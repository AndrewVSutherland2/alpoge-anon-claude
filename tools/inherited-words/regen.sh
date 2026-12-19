#!/bin/bash
# usage: regen.sh <tag> [--record]   regenerate all 15 projects from the tree before the final renaming with data/map-new.pkl
# The map is copied once, before the first project, to trees/<tag>/.map.pkl: every project is regenerated with that
# copy, and the later steps for this tag (shape.py, seal_tree.py, which seals it, and gen_names2.py) read it and not
# data/map-new.pkl, which another remap.sh may have replaced in the meantime.
# Stops at the first project that fails, with status 1. trees/<tag>/.complete is written only when every project has
# been regenerated, and apply_tree.sh refuses a tree without it: an incomplete tree is never copied over the sources.
set -euo pipefail
[ $# -ge 1 ] || { echo "usage: regen.sh <tag> [--record]" >&2; exit 1; }
W=/home/claude/grh/levent/rename2; TAG=$1; shift
# the only further argument is --record: anything else would reach run_project.py, which has options of its own
{ [ $# -eq 0 ] || { [ $# -eq 1 ] && [ "$1" = "--record" ]; }; } || { echo "usage: regen.sh <tag> [--record]" >&2; exit 1; }
# Projects of an earlier run under this tag are removed below. So the tag is a plain name, and trees/<tag> is a real
# directory directly under trees/ (not a symbolic link, which would lead the removal into another tree), as is each
# project directory that is removed; all of this is checked before anything is removed.
case "$TAG" in ''|-*|*[!A-Za-z0-9_-]*) echo "refused: the tag must be letters, digits, - or _, and not begin with -" >&2; exit 1;; esac
T="$W/trees/$TAG"
for part in "$W/trees" "$T"; do [ ! -L "$part" ] || { echo "refused: $part is a symbolic link" >&2; exit 1; }; done
# the lock of the tag, exclusive and held until this script ends: no step verifies, copies or reads this tree while it is
# being regenerated (apply_tree.sh, seal_tree.py and the others take the same lock, shared or exclusive)
LOCK="$W/trees/.lock.$TAG"
{ [ -d "$W/trees" ] && [ ! -L "$LOCK" ]; } || { echo "refused: $W/trees is missing or $LOCK is a symbolic link" >&2; exit 1; }
exec 9>>"$LOCK"
flock -n -x 9 || { echo "refused: trees/$TAG is in use by another step (one that is reading or writing it); nothing was done" >&2; exit 1; }
L="$W/logs/tool-$TAG"; SCAN="$W/data/localscan"
OCC="$W/data/occ/$TAG"                             # where --record writes the records of this run, by its tag
MAP="$T/.map.pkl"                                  # the map of this run
REC=0; [ $# -eq 1 ] && REC=1
for part in "$W/logs" "$L" "$W/data" "$SCAN" "$W/data/occ" "$OCC" "$OCC/.recorded"; do [ ! -L "$part" ] || { echo "refused: $part is a symbolic link" >&2; exit 1; }; done
mkdir -p "$T" "$L" "$SCAN"
if [ "$REC" -eq 1 ]; then mkdir -p "$OCC"; fi
[ "$(realpath "$T")" = "$(realpath "$W/trees")/$TAG" ] || { echo "refused: trees/$TAG does not resolve to a directory directly under trees/" >&2; exit 1; }
for f in "$T/.complete" "$T/.manifest" "$MAP"; do [ ! -L "$f" ] || { echo "refused: $f is a symbolic link" >&2; exit 1; }; done
{ [ -f "$W/data/map-new.pkl" ] && [ ! -L "$W/data/map-new.pkl" ]; } || { echo "refused: data/map-new.pkl is missing or is not a regular file (remap.sh)" >&2; exit 1; }
# the projects: the table's first column must be exactly these 15 names, in this order; only this fixed list is used below
PROJECTS="project-01 project-02 project-03 project-04 project-05 project-06 project-07 project-08 project-09 project-10 project-11 project-12 project-13 project-zeros project-zilber-pink"
[ "$(cut -f1 /home/claude/alpoge-lean-readable/tools/projects.tsv | tr '\n' ' ' | sed 's/ $//')" = "$PROJECTS" ] || { echo "refused: tools/projects.tsv does not list the 15 projects" >&2; exit 1; }
for p in $PROJECTS; do
  [ ! -L "$T/$p" ] || { echo "refused: trees/$TAG/$p is a symbolic link" >&2; exit 1; }
done
rm -f "$T/.complete" "$T/.complete.changing" "$T/.manifest" "$MAP"
tmp=$(mktemp "$T/.map.pkl.XXXXXXXX")              # the map of this run: a copy of its own, then moved into place
cat "$W/data/map-new.pkl" > "$tmp"
chmod 644 "$tmp"
mv -fT "$tmp" "$MAP"
# records of an earlier run under this tag do not stay: without --record there are then none, and a run that fails
# leaves no mark that its records are whole
rm -f "$OCC/.recorded"
for p in $PROJECTS; do rm -f "$OCC/$p.jsonl.gz"; done
n=0
for p in $PROJECTS; do
  rm -rf "$W/trees/$TAG/$p"; log="$L/$p.log"
  # the log is written to a file of its own and moved into place: a link standing at its name is replaced, never followed
  tmplog=$(mktemp "$L/.$p.log.XXXXXXXX")
  if ! python3 "$W/tool/run_project.py" "$p" "$MAP" "$W/trees/$TAG/$p" --verbose "$@" --dumplog "$SCAN/$TAG-$p.pkl" > "$tmplog" 2>&1; then
    mv -fT "$tmplog" "$log"                 # -T: the name itself is replaced, also if it is a link to a directory
    echo "FAILED: $p (see $log); nothing is marked complete" >&2; tail -3 "$log" >&2; exit 1
  fi
  mv -fT "$tmplog" "$log"
  found=$(find "$W/trees/$TAG/$p" -name '*.lean' -print -quit)      # an assignment of its own: a failure of find stops the script
  [ -n "$found" ] || { echo "FAILED: $p wrote no Lean file" >&2; exit 1; }
  head -2 "$log" | cut -c1-300; n=$((n+1))
done
[ "$n" -eq 15 ] || { echo "FAILED: $n projects regenerated, not 15" >&2; exit 1; }
tmp=$(mktemp "$T/.complete.XXXXXXXX")            # a new file of its own, then moved into place in one step
date -u +"%Y-%m-%dT%H:%M:%SZ $n projects" > "$tmp"        # three commands, each of which stops the script if it fails
chmod 644 "$tmp"
mv -fT "$tmp" "$T/.complete"
[ -f "$T/.complete" ] && [ ! -L "$T/.complete" ] || { echo "FAILED: the completion marker was not written" >&2; exit 1; }
if [ "$REC" -eq 1 ]; then                           # the records of all 15 projects are there: mark them as those of this run
  for p in $PROJECTS; do [ -f "$OCC/$p.jsonl.gz" ] && [ ! -L "$OCC/$p.jsonl.gz" ] || { echo "FAILED: no record archive for $p" >&2; exit 1; }; done
  tmp=$(mktemp "$OCC/.recorded.XXXXXXXX")
  cat "$T/.complete" > "$tmp"
  chmod 644 "$tmp"
  mv -fT "$tmp" "$OCC/.recorded"
fi
echo regenerated $TAG
