"""File names after the file-name review (18 Dec 2026): a delta over layout3 (the tree verified on 17 Dec). Only the files
of data/file-names.tsv with decision `rename` move, each inside its directory; every other file keeps its path.
Writes data/layout4.pkl {'path': {release module: dotted path}, 'changed': [...]} and the per-project module maps into
data/map-new.pkl (the map as it was is kept once as data/map-new.pkl.t10).   usage: layout4.py"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
import shutil
W2 = '/home/claude/grh/levent/rename2'
T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb')); tab = T['tab']
L3 = pickle.load(open(W2 + '/data/layout3.pkl', 'rb')); path = L3['path']
F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
assert os.path.exists(W2 + '/data/map-new.pkl.t10')
mp_ = pickle.load(open(W2 + '/data/map-new.pkl', 'rb')); old3 = dict(mp_['modmap'])     # the merged map, with layout3's module maps
rows = [r for r in csv.DictReader(open(W2 + '/data/file-names.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE) if r['decision'] == 'rename']
want = {r['release_module']: r['new_name'] for r in rows}
assert all(o in path for o in want)
bydir = collections.defaultdict(set)
for o, p in path.items():
    if o not in want: bydir[p.rpartition('.')[0]].add(p.rpartition('.')[2].lower())
newpath = dict(path); renum = 0
for o in sorted(want, key=lambda o: (-tab[o]['nviews'], -len(tab[o]['paths']), o)):
    d = path[o].rpartition('.')[0]; base = want[o]; nm = base; k = 2
    while nm.lower() in bydir[d] or nm.lower() in ('con', 'aux', 'nul', 'prn'): nm = f'{base}{k}'; k += 1
    if nm != base: renum += 1; print('   numbered:', path[o], '->', nm)
    bydir[d].add(nm.lower()); newpath[o] = d + '.' + nm
changed = sorted(o for o in newpath if newpath[o] != path[o])
assert len(set(newpath.values())) == len(newpath) and len({p.lower() for p in newpath.values()}) == len(newpath)
print('files renamed:', len(changed), 'of', len(want), 'decisions | needed a number:', renum, '| distinct paths:', len(set(newpath.values())), 'of', len(newpath))
modmap = {}; diff = 0; t10 = pickle.load(open(W2 + '/data/map-new.pkl.t10', 'rb'))['modmap']
for pr in PD:
    mm = {}
    for o, t in tab.items():
        if pr in t['paths']: mm[t['paths'][pr]] = newpath[o]
    for b, f_ in F['modmap'].get(pr, {}).items():
        if b not in mm: mm[b] = f_
    modmap[pr] = mm
    assert set(mm) == set(old3[pr]), pr
    diff += sum(1 for b in mm if mm[b] != t10[pr][b])
mp_['modmap'] = modmap
pickle.dump(mp_, open(W2 + '/data/map-new.pkl', 'wb')); pickle.dump(dict(path=newpath, changed=changed), open(W2 + '/data/layout4.pkl', 'wb'))
print('project module entries that change against the tree of 17 Dec:', diff)
