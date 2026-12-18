#!/usr/bin/env python3
"""final module names of the files of one project that were edited after the release (edits/edits.patch)

v6 copy of rename/tool/edited_final.py (17 Dec, inherited-words pass): reads the worktree of the readable edition
(rename2/wt) and the module map of the regeneration whose tag is given (rename2/trees/<tag>/.map.pkl, the map that
tree was regenerated and sealed with) instead of ~/alpoge-lean-readable and map-final.pkl.
usage: edited_final2.py <project> <tag>"""
import sys, os, re, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tagdirs import checked_tag, tag_map
if len(sys.argv) != 3: sys.exit('usage: edited_final2.py <project> <tag>')
P = sys.argv[1]; TAG = checked_tag(sys.argv[2]); REPO = '/home/claude/grh/levent/rename2/wt'
PD_ = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv'))
if P not in PD_: sys.exit(f'refused: {P!r} is not one of the projects of tools/projects.tsv')
D = PD_[P]
mm = pickle.load(open(tag_map(TAG), 'rb'))['modmap'].get(P, {})
for l in open(REPO + '/edits/edits.patch', encoding='utf-8'):
    m = re.match(r'^\+\+\+ b/projects/' + re.escape(D) + r'/src/(.*)\.lean$', l.rstrip('\n'))
    if m: o = m.group(1).replace('/', '.'); print(mm.get(o, o))
