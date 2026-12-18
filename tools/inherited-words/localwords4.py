"""Words that the dictionary wrote for a local name only and that mention a published result or one of the 480 words.

The review gave a neutral word (`argumentInProof_N`) to every reviewed word where it names a local variable or a
hypothesis in a proof, since such a name says nothing about what it names. That covered the words of declarations.
The dictionary also has words that it inferred from a local name's role and that stand on no declaration at all
(evidence `local role` or `context`); 218 of them mention a published result or contain one of the 480 words
(`hSiegelEqBy`, `hLogLeAbcStatement`, `hArithmeticRothAddGt`), and like every dictionary word each stands on every
local name that had the same code. This lists them with their number of occurrences in the tree and writes the fixed
table of neutral words, data/local4-assign.tsv, for all but the numbered variants of the four words that the review
kept as local names (`hNeInProof_8`, ...) and seven words that turn out to name namespaces, not locals (three in the
proof files, `definitionsAgree`, and four `artinLSeries_N` of files that no proof file imports).
usage: localwords4.py [--write]      (reads the dictionary of the published commit and wt/projects)"""
import sys, os, re, csv, io, subprocess, collections, pickle
W2 = '/home/claude/grh/levent/rename2'; R = '/home/claude/alpoge-lean-readable'
s = subprocess.run(['git', '-C', R, 'show', 'single-final:names/identifiers.tsv'], check=True, capture_output=True).stdout.decode('utf-8')
rows = list(csv.DictReader(io.StringIO(s, newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
ROOTS = eval(re.search(r'ROOTS=(\{.*?\})', open(W2 + '/tool/inventory.py').read(), re.S).group(1))
SPECIAL = ('published equality', 'published target', 'reviewed definition', 'published theorem type')
def tl(w): return [t.lower() for t in re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+", re.sub(r"[_'\d]+", ' ', w))]
Abase = {}
for r in rows:
    if r['evidence'] in SPECIAL:
        t = tuple(tl(r['readable']))
        if t: Abase.setdefault(t, r['readable'])
maxlen = max(map(len, Abase))
def hasA(w):
    t = tl(w)
    for i in range(len(t)):
        for n in range(1, min(maxlen, len(t) - i) + 1):
            k = tuple(t[i:i + n])
            if k in Abase and (n >= 2 or len(t) == 1): return Abase[k]
words = sorted({r['readable'] for r in rows if r['evidence'] in ('local role', 'context') and (set(tl(r['readable'])) & ROOTS or hasA(r['readable']))})
KEEP = ('hNeInProof', 'blockSizeImpl', 'constantSizeCImpl', 'DeductionImpl')
# not names of locals: three namespaces of the proof files, and four namespace words of files that no proof file imports
NS = ('definitionsAgree', 'definitionsAgreeSerreUniformity', 'szpiroConjectureAbcStatement', 'artinLSeries_82', 'artinLSeries_83', 'artinLSeries_84', 'artinLSeries_85')
use = [w for w in words if re.sub(r'_\d+$', '', w) not in KEEP and w not in NS]
pat = re.compile(r"(?<![A-Za-z0-9_'.])(" + '|'.join(sorted(map(re.escape, words), key=len, reverse=True)) + r")(?![A-Za-z0-9_'])")
cnt = collections.Counter()
def _stop(e): raise e
for d, _, fs in os.walk(W2 + '/wt/projects', onerror=_stop):
    for f in fs:
        if f.endswith('.lean'):
            for m in pat.finditer(open(os.path.join(d, f), encoding='utf-8').read()): cnt[m.group(1)] += 1
print('words of local names only that mention a published result or one of the 480 words:', len(words), '| occurrences in the tree:', sum(cnt.values()))
print('with a published-result word:', sum(1 for w in words if set(tl(w)) & ROOTS), '| occurrences:', sum(c for w, c in cnt.items() if set(tl(w)) & ROOTS))
print('given a neutral word:', len(use), '| occurrences:', sum(cnt[w] for w in use), '| left:', len(words) - len(use), '| occurrences:', sum(cnt[w] for w in words if w not in use))
if '--write' in sys.argv:
    taken = set(pickle.load(open(W2 + '/data/map-new.pkl', 'rb'))['local'].values()); n = 201
    with open(W2 + '/data/local4-assign.tsv', 'w', encoding='utf-8', newline='') as f:
        f.write('word\tlocal_name\n')
        for w in sorted(use, key=lambda w: (w.lower(), w)):
            name = f'argumentInProof_{n}'; f.write(f'{w}\t{name}\n'); n += 1
    print('written: data/local4-assign.tsv,', len(use), 'words, argumentInProof_201 to', n - 1)
