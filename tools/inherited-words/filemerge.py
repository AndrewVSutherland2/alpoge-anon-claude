"""File-name review: merge the readers' rows (fout/f-NN.tsv), the second check (fout/fc-NN.tsv), my reconciliations
(data/file-reconcile.tsv: id, name, contents, note) and the file decisions of packet h-40 into data/file-names.tsv.
usage: filemerge.py [--no-check]   (--no-check: before the second check exists)"""
import sys, os, re, csv, pickle, glob, collections
W2 = '/home/claude/grh/levent/rename2'
items = pickle.load(open(W2 + '/data/fileitems.pkl', 'rb')); byid = {i['id']: i for i in items}
L3 = pickle.load(open(W2 + '/data/layout3.pkl', 'rb')); path3 = L3['path']
def tsv(f): return list(csv.DictReader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
first = {}
for f in sorted(glob.glob(W2 + '/fout/f-[0-9][0-9].tsv')):
    for r in tsv(f): assert r['id'] in byid and r['id'] not in first, (f, r['id']); r['pid'] = os.path.basename(f)[:-4]; first[r['id']] = r
chk = {}
if '--no-check' not in sys.argv:
    for f in sorted(glob.glob(W2 + '/fout/fc-[0-9][0-9].tsv')):
        for r in tsv(f): assert r['id'] in byid and r['id'] not in chk, (f, r['id']); r['pid'] = os.path.basename(f)[:-4]; chk[r['id']] = r
rec = {r['id']: r for r in tsv(W2 + '/data/file-reconcile.tsv')} if os.path.exists(W2 + '/data/file-reconcile.tsv') else {}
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
# the files of the six declarations in files no proof imports (packet h-40), if decided
u = W2 + '/data/unbuilt-files.tsv'      # id, release_module, present_name, new_name, contents, reason
if os.path.exists(u):
    for r in tsv(u):
        out.append(dict(id=r['id'], release_module=r['release_module'], present_path=path3[r['release_module']].replace('.', '/') + '.lean',
                        present_name=r['present_name'], decision='keep' if r['new_name'] == r['present_name'] else 'rename', new_name=r['new_name'],
                        confidence=r.get('confidence', ''), contents=r['contents'], reason=r['reason'], first_name=r['new_name'], check=r.get('check', ''),
                        check_note=r.get('check_note', ''), reader='h-40', checker=r.get('checker', '')))
# collisions, ignoring case, inside each directory of the final layout
ov = {r['release_module']: r['new_name'] for r in out if r['decision'] == 'rename'}
bydir = collections.defaultdict(lambda: collections.defaultdict(list))
for o, p in path3.items():
    d, _, s = p.rpartition('.'); bydir[d][(ov.get(o, s)).lower()].append((o, ov.get(o, s), o in ov))
coll = [(d, k, v) for d, m in bydir.items() for k, v in m.items() if len(v) > 1 and any(x[2] for x in v)]
for d, k, v in coll: print('COLLISION in', d, ':', [(x[1], 'new' if x[2] else 'existing') for x in v])
cols = ['id', 'release_module', 'present_path', 'present_name', 'decision', 'new_name', 'confidence', 'contents', 'reason', 'first_name', 'check', 'check_note', 'reader', 'checker']
with open(W2 + '/data/file-names.tsv', 'w', encoding='utf-8', newline='') as f:
    f.write('\t'.join(cols) + '\n')
    for r in out: f.write('\t'.join(r[c].replace('\t', ' ').replace('\n', ' ') for c in cols) + '\n')
print('files:', len(out), collections.Counter(r['decision'] for r in out), '| check:', collections.Counter(r['check'] for r in out),
      '| confidence:', collections.Counter(r['confidence'] for r in out), '| collisions:', len(coll), '| unsure and not reconciled:', len(open_))
for x in open_: print('   UNSURE', x)
