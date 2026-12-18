"""Names and module paths that change in this pass, and where files outside projects/ mention them.
Writes data/changed-names.pkl {old final qualified name: new} (constants and namespace prefixes) and prints the hits."""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from layers import renamer
import subprocess
W2 = '/home/claude/grh/levent/rename2'
mp = pickle.load(open(W2 + '/data/map-new.pkl', 'rb')); F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
old = renamer({}, F['pre']); new = renamer({}, mp['pre'])
names = set(load_master())
for pr in PD:
    p = f'{WORK}/data/index-{pr}.pkl'
    if os.path.exists(p): names |= pickle.load(open(p, 'rb'))[0]
changed = {}
for n in names:
    ps = n.split('.')
    for i in range(1, len(ps) + 1):
        q = '.'.join(ps[:i]); a, b = old(q), new(q)
        if a != b: changed[a] = b
L3 = pickle.load(open(W2 + ('/data/layout4.pkl' if os.path.exists(W2 + '/data/layout4.pkl') else '/data/layout3.pkl'), 'rb')); L2 = pickle.load(open(WORK + '/data/layout2.pkl', 'rb'))
modch = {L2['path'][o]: L3['path'][o] for o in L3['path'] if L2['path'][o] != L3['path'][o]}
pickle.dump(dict(names=changed, modules=modch), open(W2 + '/data/changed-names.pkl', 'wb'))
print('qualified names (constants and prefixes) that change:', len(changed), '| modules:', len(modch))
files = subprocess.run(['git', '-C', REPO, 'ls-tree', '-r', '--name-only', 'single-final'], capture_output=True, text=True, check=True).stdout.split('\n')
files = [f for f in files if f and not f.startswith(('projects/', 'explorer/data/', 'original/', 'names/occurrences/', 'edits/base/')) and not f.endswith(('.gz', '.zst', '.png', '.ico', '.woff2', '.tar'))]
ID = re.compile(r"(?<![\w'.])(?:[^\W\d][\w'!?]*)(?:\.(?:[^\W\d][\w'!?]*))+")
hits = collections.defaultdict(collections.Counter); mh = collections.defaultdict(collections.Counter)
for f in files:
    try: s = subprocess.run(['git', '-C', REPO, 'show', 'single-final:' + f], capture_output=True, check=True).stdout.decode('utf-8')
    except Exception: continue
    for m in ID.finditer(s):
        t = m.group(0).lstrip('@'); ps = t.split('.')
        if ps[0] == '_root_': ps = ps[1:]
        for i in range(len(ps), 1, -1):
            q = '.'.join(ps[:i])
            if q in changed: hits[f][q] += 1; break
        for i in range(len(ps), 1, -1):
            q = '.'.join(ps[:i])
            if q in modch: mh[f][q] += 1; break
    for o in modch:
        pth = o.replace('.', '/') + '.lean'
        if pth in s: mh[f][pth] += s.count(pth)
print('files searched:', len(files))
print('--- files that mention a changed name')
for f, c in sorted(hits.items(), key=lambda x: -sum(x[1].values())): print(f'  {f}: {sum(c.values())} mentions of {len(c)} names; e.g. {list(c)[:3]}')
print('--- files that mention a renamed module or file')
for f, c in sorted(mh.items(), key=lambda x: -sum(x[1].values())): print(f'  {f}: {sum(c.values())}; e.g. {list(c)[:2]}')
pickle.dump(dict(hits={f: dict(c) for f, c in hits.items()}, mh={f: dict(c) for f, c in mh.items()}), open(W2 + '/data/cascade-hits.pkl', 'wb'))
