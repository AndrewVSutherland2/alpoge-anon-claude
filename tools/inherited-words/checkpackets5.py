"""Packets for the second, independent check of the third pass: packets/k-NN.md, k-NN.keys; output out/k-NN.tsv.
Items: the decisions of the first readers (out/j-*.tsv) on the items of data/items5.pkl (and of data/items5x.pkl, the
extension, if there is one), sorted by present qualified name, so cut differently from the reading packets.
Removes nothing.   usage: checkpackets5.py [items per packet] [--extension | --followers | --edits | --edits2]
(--extension: only the items of data/items5x.pkl, --followers: only those of data/items5y.pkl, --edits: only those of
data/items5z.pkl, --edits2: only those of data/items5w.pkl; each in packets
numbered after the last k packet there is)"""
import csv, glob, os, pickle, sys
W2 = '/home/claude/grh/levent/rename2'; EXT = bool({'--extension', '--followers', '--edits', '--edits2'} & set(sys.argv)); args = [a for a in sys.argv[1:] if a not in ('--extension', '--followers', '--edits', '--edits2')]
PER = int(args[0]) if args else 58
L = pickle.load(open(W2 + ('/data/items5y.pkl' if '--followers' in sys.argv else '/data/items5z.pkl' if '--edits' in sys.argv else '/data/items5w.pkl' if '--edits2' in sys.argv else '/data/items5x.pkl'), 'rb')) if EXT else pickle.load(open(W2 + '/data/items5.pkl', 'rb'))
FIRST = max([int(os.path.basename(f)[2:4]) for f in glob.glob(W2 + '/packets/k-[0-9][0-9].md')] + [0]) + 1 if EXT else 1
ans = {}
for f in sorted(glob.glob(W2 + '/out/j-*.tsv')):
    for r in csv.DictReader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE):
        assert r['key'] not in ans, r['key']; ans[r['key']] = r
missing = [i['key'] for i in L if i['key'] not in ans]; assert not missing, (len(missing), missing[:3])
L.sort(key=lambda i: (i['cur'].lower(), i['key']))
def md(n, i):
    a = ans[i['key']]; last = i['cur'].rpartition('.')[2]; kept = a['new_name'] == last
    desc, _, note = a['reason'].partition('Note:')
    o = [f"### {n}. `{last}`  ({i['kind']})", '', f"- key: `{i['key']}`", f"- present qualified name: `{i['cur']}`"]
    for f, x, y in i['places']: o.append(f"- declared in `{f}`, line{'s ' + str(x) + '-' + str(y) if y > x else ' ' + str(x)}")
    o.append(f"- **first reader: {'KEEP `' + last + '`' if kept else 'RENAME to `' + a['new_name'] + '`'}** (confidence {a['confidence']})")
    o.append(f"- first reader's description: {desc.strip()}")
    if note.strip(): o.append(f"- first reader's note: {note.strip()}")
    lab = ("why it is here (an extension item, not in the outside reviewer's list)", 'suggested name') if i.get('x') else ("outside reviewer's objection", "outside reviewer's proposal")
    for x in i['rows'][:1] + [y for y in i['rows'][1:] if y['reason'] != i['rows'][0]['reason']]: o.append(f"- {lab[0]}: {x['reason']}")
    sug = sorted({x['suggested_identifier'].rpartition('.')[2] for x in i['rows'] if x['suggested_identifier']})
    if sug: o.append(f"- {lab[1]}: {', '.join('`' + s + '`' for s in sug)}")
    return '\n'.join(o) + '\n'
BRIEF = open(W2 + '/tool/checkbrief5.md', encoding='utf-8').read()
packets = [L[k:k + PER] for k in range(0, len(L), PER)]
if len(packets) > 1 and len(packets[-1]) < PER // 3: packets[-2] += packets.pop()
for pi, pk in enumerate(packets, FIRST):
    pid = f'k-{pi:02d}'
    for ext in ('.md', '.keys'): assert not os.path.lexists(f'{W2}/packets/{pid}{ext}'), f'{pid}{ext} exists'
    with open(f'{W2}/packets/{pid}.md', 'w', encoding='utf-8') as f:
        f.write(BRIEF.replace('{PID}', pid).replace('{N}', str(len(pk))).replace('{OUT}', f'{W2}/out/{pid}.tsv').replace('{KEYS}', f'{W2}/packets/{pid}.keys'))
        f.write(f'## Items ({len(pk)})\n\n' + '\n'.join(md(n, i) for n, i in enumerate(pk, 1)))
    open(f'{W2}/packets/{pid}.keys', 'w', encoding='utf-8').write('\n'.join(i['key'] for i in pk) + '\n')
print('items:', len(L), '| packets:', len(packets), [len(p) for p in packets])
