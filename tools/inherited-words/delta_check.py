"""Check that tree B is tree A with files moved and nothing else: for every project, the module map (A path -> B path)
is a bijection onto B's files, and each B file equals its A file once the module names on A's import lines are
mapped; differences on other lines are allowed only in the files and lines listed in data/unbuilt-renames.tsv.
Every line of A has one expected line in B (its import mapped, or the line itself), and B's line must be that line:
an import of a moved module that B left as it was is a problem, like any other difference. A project that is
missing or has no Lean file in either tree is a problem too.
usage: delta_check.py <tagA> <tagB> [<map of A> <map of B>]     (trees/<tag>/<project>/...)
The map of a tree is the one it was regenerated with, trees/<tag>/.map.pkl. For two trees of before each tree kept its
map, the maps are named: each must be one of the maps kept in rename2/data (map-new.pkl*)."""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
HERE = os.path.dirname(os.path.abspath(__file__))
for d in (os.path.join(HERE, '..'), '/home/claude/grh/levent/rename2/wt/tools'):       # tools/check_unimported.py
    if os.path.exists(os.path.join(d, 'check_unimported.py')): sys.path.insert(0, d); break
from check_unimported import import_spans
sys.path.insert(0, HERE)
from tagdirs import checked_tag, tag_map, kept_map
if len(sys.argv) not in (3, 5): sys.exit('usage: delta_check.py <tagA> <tagB> [<map of A> <map of B>]')
W2 = '/home/claude/grh/levent/rename2'; A, B = checked_tag(sys.argv[1], complete=False), checked_tag(sys.argv[2], complete=False)
pA, pB = (kept_map(sys.argv[3]), kept_map(sys.argv[4])) if len(sys.argv) == 5 else (tag_map(A), tag_map(B))
mA = pickle.load(open(pA, 'rb'))['modmap']; mB = pickle.load(open(pB, 'rb'))['modmap']
allow = collections.defaultdict(set)
u = W2 + '/data/unbuilt-renames.tsv'
if os.path.exists(u):
    for r in csv.DictReader(open(u, encoding='utf-8', newline=''), delimiter='\t'): allow[(r['project'], tuple(r['base_module'].split('.')))].add(int(r['line']))
def expected(text, a2b):
    """The text that B must have for A's text: the same, with each imported module that moved replaced by its new
    name where it stands. The imports are found by the header reader of tools/check_unimported.py, so an import with
    a comment inside or after it, or with quoted components, is found like any other. Returns (text, replacements)."""
    out = []; last = 0; n = 0
    for s, e, c in import_spans(text):
        if c in a2b and a2b[c] != c: out.append(text[last:s]); out.append('.'.join(a2b[c])); last = e; n += 1
    out.append(text[last:]); return ''.join(out), n
def comps(m): return tuple(m.split('.'))             # an ordinary dotted name of the map, as components
# fixed examples: an import with a comment inside it, one with a comment attached, a quoted one; an import of another module
assert expected('import /- note -/ P.Old\nimport P.Old-- note\nimport «P».Old\nimport P.Older\n\ntheorem t : P.Old = 1 := rfl\n', {('P', 'Old'): ('P', 'New')}) == \
    ('import /- note -/ P.New\nimport P.New-- note\nimport P.New\nimport P.Older\n\ntheorem t : P.Old = 1 := rfl\n', 3)
# a module is its components: `«P.Old»` is the file P.Old.lean, not P/Old.lean, and is not the module that moved
assert expected('import «P.Old»\nimport P.Old\n', {('P', 'Old'): ('P', 'New')}) == ('import «P.Old»\nimport P.New\n', 1)
tot = collections.Counter(); bad = []
def _stop(e): raise e                               # a directory that cannot be listed stops the program: it is not skipped
def files(root):
    out = set()
    for p in (os.path.dirname(root), root):          # os.walk follows a link given as its starting point
        if os.path.islink(p): raise SystemExit('a symbolic link where a tree is compared: ' + p)
    for d, ds, fs in os.walk(root, onerror=_stop):
        for x in ds + fs:
            if os.path.islink(os.path.join(d, x)): raise SystemExit('a symbolic link in a tree that is compared: ' + os.path.join(d, x))
        for f in fs:
            if f.endswith('.lean'): out.add(tuple(os.path.relpath(os.path.join(d, f), root)[:-5].split(os.sep)))     # the module, as components
    return out
for pr in PD:
    a2b = {comps(mA[pr][b]): comps(mB[pr][b]) for b in mA[pr]}; base_of = {comps(mB[pr][b]): comps(b) for b in mB[pr]}
    da, db = f'{W2}/trees/{A}/{pr}', f'{W2}/trees/{B}/{pr}'
    fa, fb = files(da), files(db)
    if not os.path.isdir(da) or not os.path.isdir(db) or not fa or not fb:      # nothing to compare is not agreement
        bad.append((pr, 'a tree is missing or has no Lean file', len(fa), len(fb))); continue
    img = {a2b.get(x, x) for x in fa}
    if img != fb or len(img) != len(fa): bad.append((pr, 'file sets differ', len(fa), len(fb), ['/'.join(t) for t in sorted(img ^ fb)[:4]])); continue
    for x in sorted(fa):
        y = a2b.get(x, x)
        texta = open(f'{W2}/trees/{A}/{pr}/{"/".join(x)}.lean', encoding='utf-8', newline='').read()
        try: want_text, nrep = expected(texta, a2b)
        except ValueError as e: bad.append((pr, '/'.join(x), 'header cannot be read: ' + str(e))); continue
        ta = texta.split('\n'); tw = want_text.split('\n')
        tb = open(f'{W2}/trees/{B}/{pr}/{"/".join(y)}.lean', encoding='utf-8', newline='').read().split('\n')
        tot['files'] += 1; tot['moved'] += x != y; tot['imports of a moved module'] += nrep
        if len(ta) != len(tb): bad.append((pr, '/'.join(x), 'line count')); continue
        ok_lines = allow.get((pr, base_of.get(y, y)), set())      # the listed lines of that module, by its components
        for i, (la, lw, lb) in enumerate(zip(ta, tw, tb)):
            if lb == lw: tot['import lines changed'] += lw != la; continue                 # the line B must have
            if i + 1 in ok_lines: tot['listed lines in files no proof imports'] += 1; continue
            bad.append((pr, '/'.join(x), i + 1, la[:90], lb[:90], 'expected: ' + lw[:90]))
if tot['files'] == 0: bad.append(('no file was compared',))
print(dict(tot)); print('problems:', len(bad))
for b in bad[:20]: print('  ', b)
sys.exit(1 if bad else 0)
