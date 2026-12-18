"""File names after the new names: a delta over the published layout (rename/data/layout2.pkl). A file is renamed only if
(a) it is named after its principal declaration and that declaration (or the parent used in the file name) got a new
    name, or
(b) its name is an affected word and the declaration of the module that carried the word was renamed (or none of the
    module's declarations carries the word any more).
Everything else keeps its published path. Run by remap.sh after the merge: writes layout3.pkl {'path': {release module:
dotted path}} and the per-project module maps into the map, both in the directory remap.sh gives."""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from rename import Namer
from stage import stage, need, put
W2 = '/home/claude/grh/levent/rename2'; STAGE = stage()
T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb')); tab = T['tab']
L = pickle.load(open(WORK + '/data/layout2.pkl', 'rb')); path = dict(L['path'])
mp_ = pickle.load(open(need(STAGE + '/map-new.pkl'), 'rb')); F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
pre_new = {k: (v[0] if isinstance(v, tuple) else v) for k, v in mp_['pre'].items()}
pre_old = {k: (v[0] if isinstance(v, tuple) else v) for k, v in F['pre'].items()}
Nn = Namer(pre_new, {}); No = Namer(pre_old, {})
dec = mp_['dec']; M_ = load_master(); code2word, ev = load_ids()
inv = pickle.load(open(W2 + '/data/inventory.pkl', 'rb')); AFF = {v['word'] for v in inv['words'].values()}
CLS = {v['word']: v['cls'] for v in inv['words'].values()}
def camel(w):
    parts = [p for p in re.split(r"[_']+", w) if p]
    s = ''.join(p[:1].upper() + p[1:] for p in parts)
    return re.sub(r'[^A-Za-z0-9]', '', s) or 'Module'
def file_name(p, N):
    nm = camel(N.last(p)); par = p.rpartition('.')[0]
    if par in M_ and len(nm) < 10: nm = camel(N.last(par)) + nm
    return nm
def trusted_old(n):
    w = n.rpartition('.')[2]; return n in pre_old or w not in ev
affcamel = {camel(w).lower(): w for w in AFF}
want = {}; why = collections.Counter()
for o, t in tab.items():
    cur = path[o].split('.')[-1]; stem = re.sub(r'\d+$', '', cur) or cur
    p = t['principal']
    if p and trusted_old(p) and not No.last(p).startswith('_') and len(camel(No.last(p))) >= 3:
        # published name follows the principal declaration: follow it if its name changed
        if file_name(p, Nn) != file_name(p, No): want[o] = file_name(p, Nn); why['principal renamed'] += 1
        continue
    if p and p in pre_new and p not in pre_old and not Nn.last(p).startswith('_') and len(camel(Nn.last(p))) >= 3:
        want[o] = file_name(p, Nn); why['principal named now'] += 1; continue
    if stem.lower() in affcamel:
        w = affcamel[stem.lower()]
        car = [d for d in t['decls'] if d.rpartition('.')[2].lower() == w.lower()]
        ren = [d for d in car if d in pre_new and d not in pre_old]
        keptc = [d for d in car if d not in pre_new]
        if keptc: why['file word kept by a declaration of the module'] += 1; continue
        if ren:
            news = collections.Counter(camel(Nn.last(d)) for d in ren)
            want[o] = news.most_common(1)[0][0]; why['named after the renamed declaration'] += 1
        else: why['affected file word, left (no declaration of the module carries it)'] += 1
# ---- assign, keeping every unaffected file where it is
bydir = collections.defaultdict(set)
for o, pth in path.items():
    if o not in want: bydir[pth.rpartition('.')[0]].add(pth.rpartition('.')[2].lower())
newpath = dict(path); renum = 0
for o in sorted(want, key=lambda o: (-tab[o]['nviews'], -len(tab[o]['paths']), o)):
    d = path[o].rpartition('.')[0]; base = want[o]; nm = base; k = 2
    while nm.lower() in bydir[d] or nm.lower() in ('con', 'aux', 'nul', 'prn'):
        nm = f'{base}{k}'; k += 1
    if nm != base: renum += 1
    bydir[d].add(nm.lower()); newpath[o] = d + '.' + nm
changed = {o for o in newpath if newpath[o] != path[o]}
print('files to rename:', len(changed), dict(why), '| needed a number:', renum, '| distinct paths:', len(set(newpath.values())), 'of', len(newpath))
for o in sorted(changed)[:12]: print('   ', path[o], '->', newpath[o].rpartition('.')[2])
modmap = {}
for pr in PD:
    mm = {}
    for o, t in tab.items():
        if pr in t['paths']: mm[t['paths'][pr]] = newpath[o]
    old = F['modmap'].get(pr, {})
    for b, f_ in old.items():
        if b not in mm: mm[b] = f_
    modmap[pr] = mm
mp_['modmap'] = modmap
put(mp_, STAGE + '/map-new.pkl'); put(dict(path=newpath, changed=sorted(changed)), STAGE + '/layout3.pkl')
# sanity: unchanged modules map as published
bad = sum(1 for pr in PD for b, f_ in F['modmap'].get(pr, {}).items() if modmap[pr].get(b) != f_ and tab_o not in changed for tab_o in [None]) if False else 0
diff = sum(1 for pr in PD for b, f_ in F['modmap'].get(pr, {}).items() if modmap[pr].get(b) != f_)
print('project module entries that change:', diff)
