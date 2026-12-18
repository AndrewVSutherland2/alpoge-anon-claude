"""Second file-name pass: merge the readers' rows (fout/g-NN.tsv), the second check (fout/gc-NN.tsv) and my
reconciliations (data/file-reconcile3.tsv: id, name, contents, note) into data/file-names3.tsv, and append those rows
to data/file-names.tsv (after the rows of the first pass, which are not touched).
usage: filemerge.py [--no-check]   (--no-check: before the second check exists)"""
import sys, os, re, csv, pickle, glob, collections
W2 = '/home/claude/grh/levent/rename2'
items = pickle.load(open(W2 + '/data/fileitems3.pkl', 'rb')); byid = {i['id']: i for i in items}
L3 = pickle.load(open(W2 + '/data/layout4.pkl', 'rb')); path3 = L3['path']        # the layout with the first pass applied
def tsv(f): return list(csv.DictReader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
first = {}
for f in sorted(glob.glob(W2 + '/fout/g-[0-9][0-9].tsv')):
    for r in tsv(f): assert r['id'] in byid and r['id'] not in first, (f, r['id']); r['pid'] = os.path.basename(f)[:-4]; first[r['id']] = r
chk = {}
if '--no-check' not in sys.argv:
    for f in sorted(glob.glob(W2 + '/fout/gc-[0-9][0-9].tsv')):
        for r in tsv(f): assert r['id'] in byid and r['id'] not in chk, (f, r['id']); r['pid'] = os.path.basename(f)[:-4]; chk[r['id']] = r
rec = {r['id']: r for r in tsv(W2 + '/data/file-reconcile3.tsv')} if os.path.exists(W2 + '/data/file-reconcile3.tsv') else {}
assert set(first) == set(byid), sorted(set(byid) - set(first))
if chk: assert set(chk) == set(byid), sorted(set(byid) - set(chk))
RES = {'con', 'prn', 'aux', 'nul'} | {f'com{i}' for i in range(10)} | {f'lpt{i}' for i in range(10)}
out = []; open_ = []
for i in sorted(byid):
    it, a = byid[i], first[i]; c = chk.get(i)
    name, contents, verdict, note = a['new_name'], a['contents'], '', ''
    if c:
        verdict, note = c['verdict'], c['note']
        if verdict == 'name': name, contents = c['name'], c['contents']
        elif verdict == 'description': contents = c['contents']
        elif verdict == 'ok': assert c['name'] == a['new_name'], (i, c['name'], a['new_name'])
    if i in rec:
        name = rec[i]['name']; contents = rec[i]['contents'] or contents; note = (note + ' | ' if note else '') + 'reconciled: ' + rec[i]['note']
    elif verdict == 'unsure': open_.append((i, it['stem'], a['new_name'], note))
    assert re.fullmatch(r'[A-Z][A-Za-z0-9]{2,39}', name) and name.lower() not in RES, (i, name)
    out.append(dict(id=i, release_module=it['o'], present_path=it['path'].replace('.', '/') + '.lean', present_name=it['stem'],
                    decision='keep' if name == it['stem'] else 'rename', new_name=name, confidence=a['confidence'], contents=contents,
                    reason=a['reason'], first_name=a['new_name'], check=verdict, check_note=note, reader=a['pid'], checker=c['pid'] if c else ''))
# collisions, ignoring case, inside each directory of the final layout
ov = {r['release_module']: r['new_name'] for r in out if r['decision'] == 'rename'}
bydir = collections.defaultdict(lambda: collections.defaultdict(list))
for o, p in path3.items():
    d, _, s = p.rpartition('.'); bydir[d][(ov.get(o, s)).lower()].append((o, ov.get(o, s), o in ov))
coll = [(d, k, v) for d, m in bydir.items() for k, v in m.items() if len(v) > 1 and any(x[2] for x in v)]
for d, k, v in coll: print('COLLISION in', d, ':', [(x[1], 'new' if x[2] else 'existing') for x in v])
cols = ['id', 'release_module', 'present_path', 'present_name', 'decision', 'new_name', 'confidence', 'contents', 'reason', 'first_name', 'check', 'check_note', 'reader', 'checker']
line = lambda r: '\t'.join(r[c].replace('\t', ' ').replace('\n', ' ') for c in cols) + '\n'
with open(W2 + '/data/file-names3.tsv', 'w', encoding='utf-8', newline='') as f:
    f.write('\t'.join(cols) + '\n')
    for r in out: f.write(line(r))
# the table that layout4.py reads: the rows of the first pass (ids F-..., U-...) as they are, then these
allrows = [l for l in open(W2 + '/data/file-names.tsv', encoding='utf-8', newline='') if not l.startswith('G-')]
assert allrows[0] == '\t'.join(cols) + '\n' and len(allrows) == 166, len(allrows)
if '--no-append' not in sys.argv:
    with open(W2 + '/data/file-names.tsv', 'w', encoding='utf-8', newline='') as f: f.writelines(allrows + [line(r) for r in out])
print('files:', len(out), collections.Counter(r['decision'] for r in out), '| check:', collections.Counter(r['check'] for r in out),
      '| confidence:', collections.Counter(r['confidence'] for r in out), '| collisions:', len(coll), '| unsure and not reconciled:', len(open_))
for x in open_: print('   UNSURE', x)
