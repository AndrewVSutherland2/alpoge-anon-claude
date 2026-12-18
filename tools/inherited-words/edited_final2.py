#!/usr/bin/env python3
"""final module names of the files of one project that were edited after the release (edits/edits.patch)

v6 copy of rename/tool/edited_final.py (17 Dec, inherited-words pass): reads the worktree of the readable edition
(rename2/wt) and the module map of the regeneration whose tag is given (rename2/trees/<tag>/.map.pkl, the map that
tree was regenerated and sealed with) instead of ~/alpoge-lean-readable and map-final.pkl.
usage: edited_final2.py <project> <tag>"""
import sys, re, pickle
if len(sys.argv) != 3: sys.exit('usage: edited_final2.py <project> <tag>')
P = sys.argv[1]; TAG = sys.argv[2]; REPO = '/home/claude/grh/levent/rename2/wt'
D = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv'))[P]
mm = pickle.load(open(f'/home/claude/grh/levent/rename2/trees/{TAG}/.map.pkl', 'rb'))['modmap'].get(P, {})
for l in open(REPO + '/edits/edits.patch', encoding='utf-8'):
    m = re.match(r'^\+\+\+ b/projects/' + re.escape(D) + r'/src/(.*)\.lean$', l.rstrip('\n'))
    if m: o = m.group(1).replace('/', '.'); print(mm.get(o, o))
