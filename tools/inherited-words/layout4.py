"""File names after the file-name review (18 Dec 2026): a delta over layout3 (the tree verified on 17 Dec). Only the files
of data/file-names.tsv with decision `rename` move, each inside its directory; every other file keeps its path.
Run by remap.sh as its last step: writes layout4.pkl {'path': {release module: dotted path}, 'changed': [...]} and puts
the per-project module maps and the layout itself (`layout`) into the map, both in the directory remap.sh gives. With
this step the map is whole: it is the one file the regeneration and the name tables are made from. (The map of
17 December is kept as data/map-new.pkl.t10.)"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from stage import stage, need, table, put
W2 = '/home/claude/grh/levent/rename2'; STAGE = stage()
T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb')); tab = T['tab']
L3 = pickle.load(open(need(STAGE + '/layout3.pkl'), 'rb')); path = L3['path']
F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
need(W2 + '/data/map-new.pkl.t10')
mp_ = pickle.load(open(need(STAGE + '/map-new.pkl'), 'rb')); old3 = dict(mp_['modmap'])     # the merged map, with layout3's module maps
FILE_COLUMNS = ['id', 'release_module', 'present_path', 'present_name', 'decision', 'new_name', 'confidence', 'contents', 'reason', 'first_name', 'check', 'check_note', 'reader', 'checker']
allrows = table(W2 + '/data/file-names.tsv', FILE_COLUMNS)
# the table is the 244 file names that were read, each once, each with a reader, a second check that came to a verdict,
# and a name that is kept exactly or replaced by a file name: a row lost or cut short would leave a file as it was
def bad_row(r):
    if not r['reader'] or not r['checker'] or r['check'] not in ('ok', 'name', 'description'): return 'not read and checked'
    if r['confidence'] not in ('high', 'medium', 'low') or not r['contents'] or not r['reason']: return 'no confidence, contents or reason'
    if not re.fullmatch(r'[A-Z][A-Za-z0-9]{2,39}', r['new_name']): return 'not a file name'
    if r['decision'] not in ('rename', 'keep') or (r['decision'] == 'keep') != (r['new_name'] == r['present_name']): return 'decision and name disagree'
    return None
badrows = [(r['id'], bad_row(r)) for r in allrows if bad_row(r)]
if badrows or len(allrows) != 244 or len({r['id'] for r in allrows}) != 244 or len({r['release_module'] for r in allrows}) != 244:
    sys.exit(f'refused: data/file-names.tsv is not the table of the 244 file names read ({len(allrows)} rows; {badrows[:5]})')
rows = [r for r in allrows if r['decision'] == 'rename']
want = {r['release_module']: r['new_name'] for r in rows}
# The file names of the third pass (filemerge5.py), once that pass has been run: the files whose name the outside review
# objected to and which did not move with a renamed declaration. Each row was read and checked like the 244; a rename
# there replaces what December decided for the module, a keep leaves it.
rows5 = table(W2 + '/data/file-names5.tsv', FILE_COLUMNS) if os.path.lexists(W2 + '/data/file-names5.tsv') else []
bad5 = [(r['id'], bad_row(r)) for r in rows5 if bad_row(r)] + [(r['id'], 'not an id of the third pass') for r in rows5 if not re.fullmatch(r'M-\d{3}', r['id'])]
if bad5 or len({r['id'] for r in rows5}) != len(rows5) or len({r['release_module'] for r in rows5}) != len(rows5):
    sys.exit(f'refused: data/file-names5.tsv is not a table of file names read and checked ({len(rows5)} rows; {bad5[:5]})')
for r in rows5:
    before = want.get(r['release_module'], path[r['release_module']].rpartition('.')[2])
    if r['present_name'] != before: sys.exit(f"refused: data/file-names5.tsv row {r['id']} was read under the name {r['present_name']}, but the file is {before}")
    if r['decision'] == 'rename': want[r['release_module']] = r['new_name']
print('file names of the third pass:', len(rows5), 'read |', sum(r['decision'] == 'rename' for r in rows5), 'renamed')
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
print('files renamed:', len(changed), 'of', len(want), 'decisions to rename | needed a number:', renum, '| distinct paths:', len(set(newpath.values())), 'of', len(newpath))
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
mp_['modmap'] = modmap; mp_['layout'] = dict(path=newpath, changed=changed)
put(mp_, STAGE + '/map-new.pkl'); put(dict(path=newpath, changed=changed), STAGE + '/layout4.pkl')
print('project module entries that change against the tree of 17 Dec:', diff)
