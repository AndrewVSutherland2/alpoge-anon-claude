"""File names of the third pass: merge the readers' rows (fout/m-NN.tsv), the second check (fout/mc-NN.tsv) and the
decisions taken after it (data/file-reconcile5.tsv: id, name, contents, note) into data/file-names5.tsv, the table
that layout4.py reads after data/file-names.tsv. Every file must have its first reading and a check that came to a
verdict; otherwise nothing is written. The layout is that of data/map-new.pkl as remap.sh makes it WITHOUT this table
(move data/file-names5.tsv away, run remap.sh, run this, run remap.sh again): a file that has moved since it was read,
because a declaration it is named after was renamed afterwards, stops the merge and is listed.   usage: filemerge5.py"""
import sys, os, re, csv, pickle, glob, collections
W2 = '/home/claude/grh/levent/rename2'
items = pickle.load(open(W2 + '/data/fileitems5.pkl', 'rb'))
if os.path.exists(W2 + '/data/fileitems5b.pkl'): items += pickle.load(open(W2 + '/data/fileitems5b.pkl', 'rb'))      # the files whose name stayed behind
byid = {i['id']: i for i in items}; assert len(byid) == len(items)
assert not os.path.lexists(W2 + '/data/file-names5.tsv'), 'data/file-names5.tsv exists: the layout of data/map-new.pkl may already contain it'
path = pickle.load(open(W2 + '/data/map-new.pkl', 'rb'))['layout']['path']
def tsv(f): return list(csv.DictReader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
first = {}; chk = {}
for f in sorted(glob.glob(W2 + '/fout/m-[0-9][0-9].tsv')):
    for r in tsv(f): assert r['id'] in byid and r['id'] not in first, (f, r['id']); r['pid'] = os.path.basename(f)[:-4]; first[r['id']] = r
for f in sorted(glob.glob(W2 + '/fout/mc-[0-9][0-9].tsv')):
    for r in tsv(f): assert r['id'] in byid and r['id'] not in chk, (f, r['id']); r['pid'] = os.path.basename(f)[:-4]; chk[r['id']] = r
rec = {r['id']: r for r in tsv(W2 + '/data/file-reconcile5.tsv')} if os.path.exists(W2 + '/data/file-reconcile5.tsv') else {}
assert set(first) == set(byid), sorted(set(byid) - set(first))
assert set(chk) == set(byid), sorted(set(byid) - set(chk))
RES = {'con', 'prn', 'aux', 'nul'} | {f'com{i}' for i in range(10)} | {f'lpt{i}' for i in range(10)}
out = []; open_ = []; moved = []
for i in sorted(byid):
    it, a, c = byid[i], first[i], chk[i]
    if path[it['o']] != it['path']: moved.append((i, it['path'], path[it['o']], a['decision'], a['new_name'])); continue
    name, contents, verdict, note = a['new_name'], a['contents'], c['verdict'], c['note']
    assert verdict in ('ok', 'description', 'name', 'unsure'), (i, verdict)
    if verdict == 'name': name, contents = c['name'], c['contents']
    elif verdict == 'description': contents = c['contents']
    elif verdict == 'ok': assert c['name'] == a['new_name'], (i, c['name'], a['new_name'])
    if i in rec:
        name = rec[i]['name']; contents = rec[i]['contents'] or contents; note = (note + ' | ' if note else '') + 'decided after the check: ' + rec[i]['note']; verdict = verdict if verdict != 'unsure' else 'name'
    elif verdict == 'unsure': open_.append((i, it['stem'], a['new_name'], note))
    assert re.fullmatch(r'[A-Z][A-Za-z0-9]{2,39}', name) and name.lower() not in RES, (i, name)
    out.append(dict(id=i, release_module=it['o'], present_path=it['path'].replace('.', '/') + '.lean', present_name=it['stem'],
                    decision='keep' if name == it['stem'] else 'rename', new_name=name, confidence=a['confidence'], contents=contents,
                    reason=a['reason'], first_name=a['new_name'], check=verdict, check_note=note, reader=a['pid'], checker=c['pid']))
for x in open_: print('   UNSURE', x)
for x in moved: print('   MOVED SINCE IT WAS READ', x)
# collisions, ignoring case, inside each directory of the layout
ov = {r['release_module']: r['new_name'] for r in out if r['decision'] == 'rename'}
bydir = collections.defaultdict(lambda: collections.defaultdict(list))
for o, p in path.items():
    d, _, s = p.rpartition('.'); bydir[d][(ov.get(o, s)).lower()].append((o, ov.get(o, s), o in ov))
coll = [(d, k, v) for d, m in bydir.items() for k, v in m.items() if len(v) > 1 and any(x[2] for x in v)]
for d, k, v in coll: print('COLLISION in', d, ':', [(x[1], 'new' if x[2] else 'existing') for x in v])
print('files:', len(out), collections.Counter(r['decision'] for r in out), '| check:', collections.Counter(r['check'] for r in out),
      '| confidence:', collections.Counter(r['confidence'] for r in out), '| collisions:', len(coll), '| unsure and not decided:', len(open_))
if open_ or coll or moved: sys.exit('nothing written')
cols = ['id', 'release_module', 'present_path', 'present_name', 'decision', 'new_name', 'confidence', 'contents', 'reason', 'first_name', 'check', 'check_note', 'reader', 'checker']
tmp = W2 + '/data/.file-names5.tsv.tmp'
with open(tmp, 'w', encoding='utf-8', newline='') as f:
    f.write('\t'.join(cols) + '\n')
    for r in out: f.write('\t'.join(r[c].replace('\t', ' ').replace('\n', ' ') for c in cols) + '\n')
os.replace(tmp, W2 + '/data/file-names5.tsv'); print('written: data/file-names5.tsv,', len(out), 'rows')
