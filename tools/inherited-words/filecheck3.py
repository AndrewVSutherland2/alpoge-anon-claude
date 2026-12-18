"""Second-check packets for the second file-name pass (the 79 files of fileinventory3.py): fpackets/gc-NN.md from
data/fileitems3.pkl and fout/g-*.tsv.
Items are dealt so that no check packet coincides with a reading packet.   usage: filecheck.py [files per packet]"""
import sys, os, re, csv, pickle, glob, collections
W2 = '/home/claude/grh/levent/rename2'
PER = int(sys.argv[1]) if len(sys.argv) > 1 else 27
items = pickle.load(open(W2 + '/data/fileitems3.pkl', 'rb')); byid = {i['id']: i for i in items}
rows = {}
for f in sorted(glob.glob(W2 + '/fout/g-[0-9][0-9].tsv')):
    for r in csv.DictReader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE):
        assert r['id'] in byid and r['id'] not in rows, (f, r['id']); r['pid'] = os.path.basename(f)[:-4]; rows[r['id']] = r
missing = [i for i in byid if i not in rows]
assert not missing, missing
bad = [(i, r['new_name']) for i, r in rows.items() if r['decision'] not in ('keep', 'rename') or not re.fullmatch(r'[A-Z][A-Za-z0-9]{2,39}', r['new_name'])
       or (r['decision'] == 'keep' and r['new_name'] != byid[i]['stem'])]
print('rows:', len(rows), collections.Counter(r['decision'] for r in rows.values()), collections.Counter(r['confidence'] for r in rows.values()), 'malformed:', bad)
brief = open(W2 + '/tool/filecheckbrief3.md', encoding='utf-8').read()
# parallel copies: items whose files declare (nearly) the same names in another directory or namespace
DECL = re.compile(r"^(?:private |protected |noncomputable |@\[[^]]*\] )*(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([A-Za-z0-9_'.]+)", re.M)
names = {i['id']: {n.rpartition('.')[2] for n in DECL.findall(open(i['file'], encoding='utf-8').read())} for i in items}
twins = collections.defaultdict(list)
for a_ in items:
    for b_ in items:
        if a_['id'] < b_['id'] and names[a_['id']] and names[b_['id']]:
            x, y = names[a_['id']], names[b_['id']]
            if len(x & y) / len(x | y) >= 0.7: twins[a_['id']].append(b_['id']); twins[b_['id']].append(a_['id'])
print('items with a parallel copy among the items:', len(twins), '| pairs whose first readers differ:',
      sum(1 for a_ in twins for b_ in twins[a_] if a_ < b_ and rows[a_]['new_name'] != rows[b_]['new_name']))
# deal by directory blocks, offset against the reading packets: sort by (directory, id) and cut at a different size
order = sorted(items, key=lambda i: (i['path'].rpartition('.')[0], i['id']))
half = len(order) // 2; order = order[half:] + order[:half]
npk = -(-len(order) // PER); per = -(-len(order) // npk)
for k in range(npk):
    its = order[k * per:(k + 1) * per]; pid = f'gc-{k + 1:02d}'
    out = [brief.replace('{PID}', pid).replace('{N}', str(len(its))).replace('{OUT}', f'{W2}/fout/{pid}.tsv')]
    # new names by directory within this packet and overall, for the collision check
    for it in its:
        r = rows[it['id']]
        out.append(f"### {it['id']}  `{it['path'].replace('.', '/')}.lean`\n")
        out.append(f"- file: `{it['file']}` ({it['lines']} lines; in {len(it['projects'])} project(s); used by {it['nviews']} of the 56 proofs)")
        out.append(f"- present name: `{it['stem']}`")
        out.append(f"- first reader: **{r['decision']}**" + (f" as `{r['new_name']}`" if r['decision'] == 'rename' else '') + f" (confidence {r['confidence']})")
        out.append(f"- first reader's contents: {r['contents']}")
        out.append(f"- first reader's reason: {r['reason']}")
        d = it['path'].rpartition('.')[0]
        others = sorted(f"{rows[j['id']]['new_name']}" for j in items if j['path'].rpartition('.')[0] == d and j['id'] != it['id'] and rows[j['id']]['decision'] == 'rename')
        sib = it['siblings']
        out.append(f"- other files of the directory ({len(sib)}): " + ', '.join(sib[:120]) + (' ...' if len(sib) > 120 else ''))
        if others: out.append('- new names proposed for other files of this directory: ' + ', '.join(others))
        for t in twins.get(it['id'], []):
            rt = rows[t]
            out.append(f"- parallel copy (nearly the same declarations): {t} `{byid[t]['path'].replace('.', '/')}.lean`, where the first reader decided **{rt['decision']}**"
                       + (f" as `{rt['new_name']}`" if rt['decision'] == 'rename' else f" (`{rt['new_name']}`)"))
        out.append('')
    open(f'{W2}/fpackets/{pid}.md', 'w', encoding='utf-8').write('\n'.join(out) + '\n')
    open(f'{W2}/fpackets/{pid}.ids', 'w').write('\n'.join(i['id'] for i in its) + '\n')
    print(pid, len(its), 'files; from reading packets', sorted({rows[i['id']]['pid'] for i in its}))
