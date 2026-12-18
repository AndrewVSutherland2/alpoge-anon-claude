"""Second-check packets for the file names of the third pass: fpackets/mc-NN.md from data/fileitems5.pkl and
fout/m-*.tsv. Items are dealt so that no check packet coincides with a reading packet. Removes nothing.
usage: filecheck5.py [files per packet] [--stale]   (--stale: the files of data/fileitems5b.pkl, whose name stayed behind
a declaration that the pass renamed; in packets after the last mc packet)"""
import sys, os, re, csv, pickle, glob, collections
W2 = '/home/claude/grh/levent/rename2'
STALE = '--stale' in sys.argv; _a = [x for x in sys.argv[1:] if x != '--stale']; PER = int(_a[0]) if _a else 19
items = pickle.load(open(W2 + ('/data/fileitems5b.pkl' if STALE else '/data/fileitems5.pkl'), 'rb')); byid = {i['id']: i for i in items}
rows = {}
for f in sorted(glob.glob(W2 + '/fout/m-[0-9][0-9].tsv')):
    for r in csv.DictReader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE):
        if r['id'] not in byid: continue                 # a row of the other part
        assert r['id'] not in rows, (f, r['id']); r['pid'] = os.path.basename(f)[:-4]; rows[r['id']] = r
missing = [i for i in byid if i not in rows]
assert not missing, missing
bad = [(i, r['new_name']) for i, r in rows.items() if r['decision'] not in ('keep', 'rename') or not re.fullmatch(r'[A-Z][A-Za-z0-9]{2,39}', r['new_name'])
       or (r['decision'] == 'keep') != (r['new_name'] == byid[i]['stem']) or r['confidence'] not in ('high', 'medium', 'low') or not r['contents'] or not r['reason']]
print('rows:', len(rows), collections.Counter(r['decision'] for r in rows.values()), collections.Counter(r['confidence'] for r in rows.values()), 'malformed:', bad)
assert not bad
brief = open(W2 + '/tool/filecheckbrief5.md', encoding='utf-8').read()
order = sorted(items, key=lambda i: (i['path'].rpartition('.')[0], i['id']))
half = len(order) // 2; order = order[half:] + order[:half]
LABEL = 'why it is here' if STALE else "the reviewer's objection"
FIRSTP = max([int(os.path.basename(f)[3:5]) for f in glob.glob(W2 + '/fpackets/mc-[0-9][0-9].md')] + [0]) + 1 if STALE else 1
npk = -(-len(order) // PER); per = -(-len(order) // npk)
for k in range(npk):
    its = order[k * per:(k + 1) * per]; pid = f'mc-{FIRSTP + k:02d}'
    for ext in ('.md', '.ids'): assert not os.path.lexists(f'{W2}/fpackets/{pid}{ext}'), f'{pid}{ext} exists'
    out = [brief.replace('{PID}', pid).replace('{N}', str(len(its))).replace('{OUT}', f'{W2}/fout/{pid}.tsv')]
    if STALE: out.append("""**The files of this packet were not in the reviewer's list.** Each is here because it was still named after a
declaration of the file that the third pass renamed: the declaration has its new name in the tree you read, and the
file name stayed behind. So there is no reviewer's objection and no proposal; "why it is here" takes their place. The
tree you read has all the names of the third pass, and `names/renames.tsv` lists them (basis `Third review, renamed`
or `Third review, kept`).
""")
    for it in its:
        r = rows[it['id']]
        out.append(f"### {it['id']}  `{it['path'].replace('.', '/')}.lean`\n")
        out.append(f"- file: `{it['file']}` ({it['lines']} lines; in {len(it['projects'])} project(s); used by {it['nviews']} of the 56 proofs)")
        out.append(f"- present name: `{it['stem']}`")
        out.append(f"- {LABEL}: {it['objection']}")
        if not STALE: out.append(f"- the reviewer's proposal: `{it['proposal']}`" if it['proposal'] else "- the reviewer made no proposal")
        out.append(f"- first reader: **{r['decision']}**" + (f" as `{r['new_name']}`" if r['decision'] == 'rename' else '') + f" (confidence {r['confidence']})")
        out.append(f"- first reader's contents: {r['contents']}")
        out.append(f"- first reader's reason: {r['reason']}")
        d = it['path'].rpartition('.')[0]
        others = sorted(f"{rows[j['id']]['new_name']}" for j in items if j['path'].rpartition('.')[0] == d and j['id'] != it['id'] and rows[j['id']]['decision'] == 'rename')
        sib = it['siblings']
        out.append(f"- other files of the directory ({len(sib)}): " + ', '.join(sib[:120]) + (' ...' if len(sib) > 120 else ''))
        if others: out.append('- new names proposed for other files of this directory: ' + ', '.join(others))
        out.append('')
    open(f'{W2}/fpackets/{pid}.md', 'w', encoding='utf-8').write('\n'.join(out) + '\n')
    open(f'{W2}/fpackets/{pid}.ids', 'w').write('\n'.join(i['id'] for i in its) + '\n')
    print(pid, len(its), 'files; from reading packets', sorted({rows[i['id']]['pid'] for i in its}))
