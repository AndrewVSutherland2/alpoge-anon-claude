#!/bin/bash
# the whole map: readers + second check + reconcile -> derived names -> file names. Writes data/map-new.pkl
set -euo pipefail
W=/home/claude/grh/levent/rename2
python3 $W/tool/merge2.py --no-derived --quiet > $W/logs/merge-pass1.log 2>&1
python3 $W/tool/derive.py > $W/logs/derive.log 2>&1
python3 $W/tool/merge2.py > $W/logs/merge.log 2>&1
python3 $W/tool/layout3.py > $W/logs/layout3.log 2>&1
python3 $W/tool/layout4.py > $W/logs/layout4.log 2>&1
grep -E "^second check|^packets merged|^issues|^confidence" $W/logs/merge.log | cut -c1-400
head -1 $W/logs/derive.log | cut -c1-200; head -1 $W/logs/layout3.log | cut -c1-200
