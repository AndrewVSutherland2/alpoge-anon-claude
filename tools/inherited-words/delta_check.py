"""Check that tree B is tree A with files moved and nothing else: for every project, the module map (A path -> B path)
is a bijection onto B's files, and each B file equals its A file once the module names on A's import lines are
mapped; differences on other lines are allowed only in the files and lines listed in data/unbuilt-renames.tsv.
Every line of A has one expected line in B (its import mapped, or the line itself), and B's line must be that line:
an import of a moved module that B left as it was is a problem, like any other difference. A project that is
missing or has no Lean file in either tree is a problem too.
usage: delta_check.py <tagA> <tagB> [<map of A> <map of B>]     (trees/<tag>/<project>/...; the maps default to
data/map-new.pkl.t10 and data/map-new.pkl)"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
W2 = '/home/claude/grh/levent/rename2'; A, B = sys.argv[1], sys.argv[2]
pA, pB = (sys.argv[3], sys.argv[4]) if len(sys.argv) > 4 else (W2 + '/data/map-new.pkl.t10', W2 + '/data/map-new.pkl')
mA = pickle.load(open(pA, 'rb'))['modmap']; mB = pickle.load(open(pB, 'rb'))['modmap']
allow = collections.defaultdict(set)
u = W2 + '/data/unbuilt-renames.tsv'
if os.path.exists(u):
    for r in csv.DictReader(open(u, encoding='utf-8', newline=''), delimiter='\t'): allow[(r['project'], r['base_module'])].add(int(r['line']))
IMP = re.compile(r'^(\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?)(\S+)(.*)$')
tot = collections.Counter(); bad = []
def files(root):
    out = set()
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith('.lean'): out.add(os.path.relpath(os.path.join(d, f), root)[:-5].replace('/', '.'))
    return out
for pr in PD:
    a2b = {mA[pr][b]: mB[pr][b] for b in mA[pr]}; base_of = {mB[pr][b]: b for b in mB[pr]}
    da, db = f'{W2}/trees/{A}/{pr}', f'{W2}/trees/{B}/{pr}'
    fa, fb = files(da), files(db)
    if not os.path.isdir(da) or not os.path.isdir(db) or not fa or not fb:      # nothing to compare is not agreement
        bad.append((pr, 'a tree is missing or has no Lean file', len(fa), len(fb))); continue
    img = {a2b.get(x, x) for x in fa}
    if img != fb or len(img) != len(fa): bad.append((pr, 'file sets differ', len(fa), len(fb), sorted(img ^ fb)[:4])); continue
    for x in sorted(fa):
        y = a2b.get(x, x)
        ta = open(f'{W2}/trees/{A}/{pr}/{x.replace(".", "/")}.lean', encoding='utf-8', newline='').read().split('\n')
        tb = open(f'{W2}/trees/{B}/{pr}/{y.replace(".", "/")}.lean', encoding='utf-8', newline='').read().split('\n')
        tot['files'] += 1; tot['moved'] += x != y
        if len(ta) != len(tb): bad.append((pr, x, 'line count')); continue
        ok_lines = allow.get((pr, base_of.get(y, y)), set())
        for i, (la, lb) in enumerate(zip(ta, tb)):
            m = IMP.match(la)
            want = m.group(1) + a2b.get(m.group(2), m.group(2)) + m.group(3) if m else la     # the line B must have
            if lb == want: tot['import lines changed'] += want != la; continue
            if i + 1 in ok_lines: tot['listed lines in files no proof imports'] += 1; continue
            bad.append((pr, x, i + 1, la[:90], lb[:90], 'expected: ' + want[:90]))
if tot['files'] == 0: bad.append(('no file was compared',))
print(dict(tot)); print('problems:', len(bad))
for b in bad[:20]: print('  ', b)
sys.exit(1 if bad else 0)
