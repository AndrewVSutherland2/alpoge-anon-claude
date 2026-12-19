"""Machine-made words built on a replaced word follow it where the referent is clear: a declaration whose word contains
an affected word (`relativeInequalityAt_8`, `iffRelativeInequalityAt`) and which depends on carriers of that word that
all got ONE new name (now or in December) gets the new name substituted. Run by remap.sh between the two passes of
merge2.py: it reads the map of the first pass and writes derived-names.tsv, both in the directory remap.sh gives.
Names set by hand where the rule finds the wrong referent, and the three names that still mentioned a reviewed word
after following and were therefore read by two readers, are in data/derived-overrides.tsv (release_name, new_name,
follows, basis, confidence, description, note) and replace the rule's result for those rows; a row that the rule does not produce
is an error. Where `basis` is given the row was read: merge2.py and gen_names2.py take its basis and description."""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from stage import stage, need, table
W2 = '/home/claude/grh/levent/rename2'; STAGE = stage()
D = pickle.load(open(need(W2 + '/data/derived.pkl'), 'rb')); mp_ = pickle.load(open(need(STAGE + '/map-pass1.pkl'), 'rb'))
dec = mp_['dec']; rel = pickle.load(open(W2 + '/data/relmap.pkl', 'rb')); code2word, ev = load_ids()
F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb')); pre_old = F['pre']
inv = pickle.load(open(W2 + '/data/inventory.pkl', 'rb')); code_of = {v['word']: c for c, v in inv['words'].items()}
def base_of(rn):
    if rn in rel: return rel[rn]
    cs = rn.split('.'); j = len(cs)
    while j > 0 and '.'.join(cs[:j]) not in rel: j -= 1
    return '.'.join(([rel['.'.join(cs[:j])]] if j else []) + [code2word.get(c, c) for c in cs[j:]])
def decision(prefix):
    """('renamed', new) / ('kept', word) / ('unknown', None) for the entity with this release prefix"""
    b = base_of(prefix)
    if b in dec: return ('renamed', dec[b]['new']) if dec[b]['new'] != dec[b]['cur'] else ('kept', dec[b]['cur'])
    if b in pre_old: return ('renamed', pre_old[b][0])
    return ('kept', b.rpartition('.')[2])
out = []; stats = collections.Counter()
for o, d in sorted(D.items()):
    b = base_of(o)
    if b in dec or b in pre_old: stats['itself an item or named in December'] += 1; continue
    code = code_of[d['stem']]
    pref = set()
    for c in d['carriers']:
        cs = c.split('.'); pref.add('.'.join(cs[:cs.index(code) + 1]))
    if not pref: stats['no carrier among its dependencies'] += 1; continue
    ds = {decision(p) for p in pref}
    if any(k == 'kept' for k, n in ds): stats['depends on a carrier that keeps the word'] += 1; continue
    news = {n for k, n in ds}
    if len(news) != 1: stats['carriers got different names'] += 1; continue
    N = next(iter(news))
    if '_' in N or len(N) < 3: stats['new name is a statement name, not substituted'] += 1; continue
    w = d['word']; stem = ''.join(p[:1].upper() + p[1:] if i else p for i, p in enumerate(d['stem'].split('_')))
    m = re.search(re.escape(stem[1:]), w[1:]) if w[:1].lower() == stem[:1].lower() and w[1:].startswith(stem[1:]) else None
    pos = 0 if m is not None and m.start() == 0 else None
    if pos is None:
        mm = re.search('(?i:' + re.escape(stem[:1]) + ')' + re.escape(stem[1:]), w)
        if not mm: stats['stem not found literally'] += 1; continue
        pos = mm.start()
    first = w[pos]; rep = (N[:1].upper() if first.isupper() else N[:1].lower()) + N[1:]
    neww = w[:pos] + rep + w[pos + len(stem):]
    if neww == w: stats['unchanged'] += 1; continue
    out.append((o, b, w, neww, d['stem'], N, d['final'])); stats['follows'] += 1
ov = W2 + '/data/derived-overrides.tsv'
if need(ov):
    O = {r['release_name']: r for r in table(ov, ['release_name', 'new_name', 'follows', 'basis', 'confidence', 'description', 'note'])}
    # a row whose declaration has since been decided by itself (the third review read it) is superseded by that decision
    superseded = {o for o in O if base_of(o) in dec}; stats['rows of derived-overrides.tsv superseded by a decision'] = len(superseded)
    missing = set(O) - superseded - {r[0] for r in out}; assert not missing, ('derived-overrides.tsv names rows the rule does not produce', sorted(missing))
    out = [(o, b, w, O[o]['new_name'], stem, O[o]['follows'], fin) if o in O else (o, b, w, neww, stem, N, fin) for o, b, w, neww, stem, N, fin in out]
    stats['set by hand (derived-overrides.tsv)'] = len(set(O) - superseded)
with open(STAGE + '/derived-names.tsv', 'w', encoding='utf-8') as f:
    f.write('release_name\tbase_name\tcurrent_word\tnew_name\tstem\tfollows\tfinal_name\n')
    for r in out: f.write('\t'.join(r) + '\n')
print(dict(stats)); print('by stem:', collections.Counter(r[4] for r in out).most_common(15))
for r in out[:12]: print('   ', r[6], '->', r[3])
