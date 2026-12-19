"""Third pass (18 Dec 2026): merge the first readers' rows (out/j-NN.tsv), the second check (out/k-NN.tsv) and the
decisions taken after it (data/third-reconcile.tsv: key, name, description, note) into data/third-pass.tsv, one row for
each item of data/items5.pkl (and data/items5x.pkl, items5y.pkl, items5z.pkl and items5w.pkl, the extensions). Every item must have its first reading and its
check, and the check must have come to a verdict (an `unsure` needs a row of third-reconcile.tsv); otherwise nothing is
written.   usage: third.py [--partial]   (--partial: report on what is there, write nothing)"""
import csv, glob, os, pickle, re, sys, collections
W2 = '/home/claude/grh/levent/rename2'; PARTIAL = '--partial' in sys.argv
L = pickle.load(open(W2 + '/data/items5.pkl', 'rb'))
if os.path.exists(W2 + '/data/items5x.pkl'): L += pickle.load(open(W2 + '/data/items5x.pkl', 'rb'))
if os.path.exists(W2 + '/data/items5y.pkl'): L += pickle.load(open(W2 + '/data/items5y.pkl', 'rb'))      # the followers
if os.path.exists(W2 + '/data/items5z.pkl'): L += pickle.load(open(W2 + '/data/items5z.pkl', 'rb'))      # cited in edits/EDITS.md
if os.path.exists(W2 + '/data/items5w.pkl'): L += pickle.load(open(W2 + '/data/items5w.pkl', 'rb'))      # named by the reader of those
def rows(pat, cols):
    out = {}
    for f in sorted(glob.glob(pat)):
        raw = list(csv.reader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
        assert raw and raw[0] == cols, (f, raw[:1])
        for r in raw[1:]:
            assert len(r) == len(cols), (f, r[:1]); d = dict(zip(cols, r)); d['pid'] = os.path.basename(f)[:-4]
            assert d['key'] not in out, (f, d['key']); out[d['key']] = d
    return out
first = rows(W2 + '/out/j-[0-9][0-9].tsv', ['key', 'new_name', 'confidence', 'reason'])
chk = rows(W2 + '/out/k-[0-9][0-9].tsv', ['key', 'verdict', 'name', 'description', 'note'])
rec = {}
if os.path.exists(W2 + '/data/third-reconcile.tsv'):
    for r in csv.DictReader(open(W2 + '/data/third-reconcile.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE):
        assert r['key'] not in rec and set(r) == {'key', 'name', 'description', 'note'}, r['key']; rec[r['key']] = r
keys = {i['key'] for i in L}
assert set(first) <= keys and set(chk) <= keys and set(rec) <= keys, (sorted(set(first) - keys)[:2], sorted(set(chk) - keys)[:2], sorted(set(rec) - keys)[:2])
ID = re.compile(r"[A-Za-z_][A-Za-z0-9_']*"); PAD = re.compile(r'(Impl|InProof)$|_\d+$')
# descriptions that cite a declaration by a word which this pass itself replaced (the reader wrote before the other
# reading was merged): data/third-desc-names.tsv gives, for an item, the old word and the name that now stands; the
# word must occur in the description as a whole name, and is replaced there
DESC = collections.defaultdict(list)
if os.path.exists(W2 + '/data/third-desc-names.tsv'):
    for r in csv.DictReader(open(W2 + '/data/third-desc-names.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE):
        assert set(r) == {'key', 'old', 'new'} and r['key'] in keys, r; DESC[r['key']].append((r['old'], r['new']))
def cite(k, desc):
    for a_, b_ in DESC.get(k, ()):
        pat = re.compile(r"(?<![A-Za-z0-9_'.])" + re.escape(a_) + r"(?![A-Za-z0-9_'])")
        assert pat.search(desc), (k, a_, 'is not cited in the description')
        desc = pat.sub(b_, desc); stats['a replaced name in a description brought up to date'] += 1
    return desc
clean = lambda s: re.sub(r'\s+', ' ', s.partition('Note:')[0]).strip()
out = []; problems = []; stats = collections.Counter()
for i in sorted(L, key=lambda i: i['key']):
    k = i['key']; present = i['cur'].rpartition('.')[2]; a = first.get(k); c = chk.get(k)
    if a is None or c is None:
        problems.append((k, 'no first reading' if a is None else 'no second check')); continue
    name, desc, note, verdict = a['new_name'], clean(a['reason']), c['note'].strip(), c['verdict'].strip()
    if verdict not in ('ok', 'description', 'name', 'unsure'): problems.append((k, 'verdict ' + verdict)); continue
    if verdict == 'ok' and c['name'] != a['new_name']: problems.append((k, f"ok, but the check names {c['name']} and the reader {a['new_name']}")); continue
    if verdict in ('description', 'name') or (verdict == 'ok' and clean(c['description'])): desc = clean(c['description']) or desc
    if verdict == 'name': name = c['name'].strip()
    if k in rec:
        name = rec[k]['name'] or name; desc = clean(rec[k]['description']) or desc; note = (note + ' | ' if note else '') + 'decided after the check: ' + rec[k]['note']
    elif verdict == 'unsure': problems.append((k, 'unsure and not decided: ' + note[:120])); continue
    desc = cite(k, desc)
    if not ID.fullmatch(name) or not desc or '\t' in desc: problems.append((k, f'name {name!r} or description')); continue
    if name != present and PAD.search(name) and name != a['new_name']: problems.append((k, 'padded new name ' + name)); continue
    conf = a['confidence'] if name == a['new_name'] else 'reviewed'
    sug = sorted({x['suggested_identifier'].rpartition('.')[2] for x in i['rows'] if x.get('suggested_identifier')})
    dec = 'keep' if name == present else 'rename'
    stats[dec] += 1; stats['check: ' + verdict] += 1
    if dec == 'rename': stats['renamed: as the review proposed' if name in sug else 'renamed: another name'] += 1
    if name != a['new_name']: stats['name not the first reader\'s'] += 1
    out.append(dict(key=k, release_name=i['release'], kind=i['kind'], present_name=present, decision=dec, new_name=name, confidence=conf, description=desc,
                    first_name=a['new_name'], check=verdict, check_note=note, reader=a['pid'], checker=c['pid'], proposal=' | '.join(sug),
                    how=i['rows'][0].get('branch_basis', ''), present_qualified=i['cur']))
print('items:', len(L), '| merged:', len(out), '| problems:', len(problems), dict(stats))
for p in problems[:15]: print('   PROBLEM', p)
# one word, several new names: to be looked at (they can be different things under one old word, or the same thing named twice)
byw = collections.defaultdict(set)
for r in out:
    if r['decision'] == 'rename': byw[r['present_name']].add(r['new_name'])
multi = {w: sorted(v) for w, v in byw.items() if len(v) > 1}
print('old words that got more than one new name:', len(multi))
if '--words' in sys.argv:
    for w, v in sorted(multi.items()): print('  ', w, '->', v)
# two items of one namespace with one new name
ns = collections.defaultdict(set)              # (namespace, new name) -> the present qualified names that get it
for r in out: ns[(r['present_qualified'].rpartition('.')[0], r['new_name'])].add(r['present_qualified'])
dup = {k: sorted(v) for k, v in ns.items() if len(v) > 1}; print('one namespace, one new name, two different items:', len(dup), list(dup.items())[:4])
if problems or PARTIAL: sys.exit(1 if problems and not PARTIAL else 0)
cols = ['key', 'release_name', 'kind', 'present_name', 'decision', 'new_name', 'confidence', 'description', 'first_name', 'check', 'check_note', 'reader', 'checker', 'proposal', 'how', 'present_qualified']
tmp = W2 + '/data/.third-pass.tsv.tmp'
with open(tmp, 'w', encoding='utf-8', newline='') as f:
    f.write('\t'.join(cols) + '\n')
    for r in out: f.write('\t'.join(r[c].replace('\t', ' ').replace('\n', ' ') for c in cols) + '\n')
os.replace(tmp, W2 + '/data/third-pass.tsv'); print('written: data/third-pass.tsv,', len(out), 'rows')
