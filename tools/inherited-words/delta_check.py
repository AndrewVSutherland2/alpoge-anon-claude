"""Check that tree B is tree A with files moved and nothing else: for every project, the module map (A path -> B path)
is a bijection onto B's files, and each B file equals its A file once the module names on A's import lines are
mapped; differences on other lines are allowed only in the files and lines listed in data/unbuilt-renames.tsv.
usage: delta_check.py <tagA> <tagB>     (trees/<tag>/<project>/...)"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
W2 = '/home/claude/grh/levent/rename2'; A, B = sys.argv[1], sys.argv[2]
mA = pickle.load(open(W2 + '/data/map-new.pkl.t10', 'rb'))['modmap']; mB = pickle.load(open(W2 + '/data/map-new.pkl', 'rb'))['modmap']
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
    fa, fb = files(f'{W2}/trees/{A}/{pr}'), files(f'{W2}/trees/{B}/{pr}')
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
            if la == lb: continue
            m = IMP.match(la)
            if m and m.group(1) + a2b.get(m.group(2), m.group(2)) + m.group(3) == lb: tot['import lines changed'] += 1; continue
            if i + 1 in ok_lines: tot['listed lines in files no proof imports'] += 1; continue
            bad.append((pr, x, i + 1, la[:90], lb[:90]))
print(dict(tot)); print('problems:', len(bad))
for b in bad[:20]: print('  ', b)
