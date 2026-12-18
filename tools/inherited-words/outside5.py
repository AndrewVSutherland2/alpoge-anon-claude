"""Names and paths outside projects/ after a renaming: the README, further/ (statements, bridges, bridges to Formal
Conjectures, the table and its README) and tools/extras/*.lean cite declarations of the projects by qualified name and
files by path. Rewrites, in the work tree, every qualified name and every project path that changes between the trees
of two tags, and reports what it changed and what it could not place. Lean files are only ever changed in tokens that
are a declaration or namespace of the old tree, replaced by the same in the new one.
usage: outside5.py <old tag> <new tag> [--write]     (without --write: report only)"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from rename import Namer
import glob, subprocess
W2 = '/home/claude/grh/levent/rename2'; WT = W2 + '/wt'; P3 = '/home/claude/grh/levent/pr3review/mine'
OLD, NEW = sys.argv[1], sys.argv[2]; WRITE = '--write' in sys.argv
rel = pickle.load(open(W2 + '/data/relmap.pkl', 'rb')); loc = pickle.load(open(P3 + '/loc.pkl', 'rb'))
def load(tag):
    mp = pickle.load(open(f'{W2}/trees/{tag}/.map.pkl', 'rb')); N = Namer({k: v[0] for k, v in mp['pre'].items()}, {})
    return {o: N.rename(rel[o]) for o in loc if o in rel}, mp['layout']['path'], mp['modmap']
a, la, ma = load(OLD); b, lb, mb = load(NEW)
# every prefix of a declaration's qualified name: old -> new (a namespace moves as its declarations do)
pre = {}; clash = set()
for o in a:
    x, y = a[o].split('.'), b[o].split('.')
    if len(x) != len(y): clash.add(a[o]); continue
    for k in range(1, len(x) + 1):
        p, q = '.'.join(x[:k]), '.'.join(y[:k])
        if pre.setdefault(p, q) != q: clash.add(p)
changed = {p: q for p, q in pre.items() if p != q and p not in clash}
print('prefixes that change:', len(changed), '| prefixes that go to two different names (left alone, reported if met):', len(clash & {p for p, q in pre.items()}))
# file paths: project directory + module path
PM = dict(l.rstrip('\n').split('\t') for l in open(WT + '/tools/projects.tsv', encoding='utf-8'))
paths = {}
for pr in ma:
    for m, old in ma[pr].items():
        new = mb[pr][m]
        if old != new: paths[f"projects/{PM[pr]}/src/{old.replace('.', '/')}.lean"] = f"projects/{PM[pr]}/src/{new.replace('.', '/')}.lean"
modules = {}
for pr in ma:
    for m, old in ma[pr].items():
        if old != mb[pr][m]: modules.setdefault(old, set()).add(mb[pr][m])
modules = {k: next(iter(v)) for k, v in modules.items() if len(v) == 1}
print('project file paths that change:', len(paths), '| module names that change:', len(modules))
TOK = re.compile(r"(?<![A-Za-z0-9_'.])[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
PATH = re.compile(r"projects/[0-9]{2}-[a-z0-9-]+/src/[A-Za-z0-9_/]+\.lean")
files = sorted(['README.md', 'further/README.md', 'further/theorems.tsv', 'edits/EDITS.md'] + [os.path.relpath(f, WT) for d in ('further/statements', 'further/bridges', 'further/formal-conjectures', 'tools/extras')
                                                                                      for f in glob.glob(f'{WT}/{d}/*.lean')])
tot = collections.Counter(); met = collections.Counter(); words = {p.rpartition('.')[2] for p, q in changed.items() if p.rpartition('.')[2] != q.rpartition('.')[2]}
for f in files:
    t = open(f'{WT}/{f}', encoding='utf-8', newline='').read(); n = collections.Counter()
    def tok(m):
        s = m.group(0); cs = s.split('.')
        for k in range(len(cs), 0, -1):
            p = '.'.join(cs[:k])
            if p in clash and p in pre and k == len(cs): met[p] += 1
            if p in changed:
                n['names'] += 1; return changed[p] + s[len(p):]
            if p in modules and f.endswith('.lean') and k == len(cs):         # an import line
                n['imports'] += 1; return modules[p]
        return s
    def pth(m):
        s = m.group(0)
        if s in paths: n['paths'] += 1; return paths[s]
        return s
    t2 = PATH.sub(pth, t); t2 = TOK.sub(tok, t2)
    left = collections.Counter(w for w in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", t2) if w in words and len(w) >= 12)
    if n or left: print(f"   {f}: {dict(n)}" + (f" | still spelled like a replaced name (check by hand): {dict(left.most_common(6))}" if left else ''))
    tot.update(n)
    if WRITE and t2 != t: open(f'{WT}/{f}', 'w', encoding='utf-8', newline='').write(t2)
print('total:', dict(tot), '| written' if WRITE else '| nothing written (report only)')
if met: print('cited names that go to two different names:', dict(met))
