"""File names of the third pass (18 Dec 2026): reading packets for the files whose name the outside review objected to
(astra-review/remaining-names.tsv, kind `module`) and which did not move with a declaration that the third pass
renamed, and are not named after a declaration that the third pass read and kept. Run when the work tree holds the
tree of <tag> (the third pass applied): the readers read that tree.
Writes data/fileitems5.pkl, fpackets/m-NN.md and .ids. Removes nothing.   usage: filepackets5.py <tag> [files per packet] [--dry]"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
import csv
W2 = '/home/claude/grh/levent/rename2'; WT = W2 + '/wt'
args = [x for x in sys.argv[1:] if x != '--dry']; TAG = args[0]; PER = int(args[1]) if len(args) > 1 else 19
tsv = lambda f: list(csv.DictReader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
R = [r for r in tsv(W2 + '/astra-review/remaining-names.tsv') if r['kind'] == 'module']
a = pickle.load(open(W2 + '/trees/t22/.map.pkl', 'rb'))['layout']['path']          # the layout the review read
b = pickle.load(open(f'{W2}/trees/{TAG}/.map.pkl', 'rb'))['layout']['path']        # the layout of the tree in the work tree
tab = pickle.load(open(WORK + '/data/modtable.pkl', 'rb'))['tab']
fn = {r['release_module']: r for r in tsv(W2 + '/data/file-names.tsv')}
T = tsv(W2 + '/data/third-pass.tsv')
items5 = pickle.load(open(W2 + '/data/items5.pkl', 'rb')) + pickle.load(open(W2 + '/data/items5x.pkl', 'rb'))
if os.path.exists(W2 + '/data/items5y.pkl'): items5 += pickle.load(open(W2 + '/data/items5y.pkl', 'rb'))
byk = {i['key']: i for i in items5}; inv = {p: o for o, p in a.items()}
norm = lambda s: re.sub(r"[^a-z0-9]", '', s.lower())
bymod = collections.defaultdict(list)                  # release module -> rows of the third pass for declarations in it
for r in T:
    for f, x, y in byk[r['key']]['places']:
        o = inv.get(f.split('/src/', 1)[1][:-5].replace('/', '.'))
        if o and r not in bymod[o]: bymod[o].append(r)
items = []; cnt = collections.Counter()
assert len({r['release_module'] for r in R}) == len(R)
for r in R:
    o = r['release_module']; stem = a[o].rpartition('.')[2]
    if a[o] != b[o]: cnt['moved with a declaration that the third pass renamed'] += 1; continue
    same = [x for x in bymod[o] if norm(x['present_name']) == norm(stem)]
    if same and all(x['decision'] == 'keep' for x in same): cnt['named after a declaration that the third pass read and kept'] += 1; continue
    pr = sorted(tab[o]['paths'])[0]; fp = f"{WT}/projects/{PD[pr]}/src/{b[o].replace('.', '/')}.lean"
    assert os.path.exists(fp), fp
    txt = open(fp, encoding='utf-8').read()
    items.append(dict(o=o, path=b[o], file=fp, project=pr, projects=sorted(tab[o]['paths']), nviews=tab[o]['nviews'], lines=txt.count('\n') + 1, stem=stem,
                      objection=r['reason'], proposal=r['suggested_identifier'].rpartition('.')[2], third=bymod[o], december=fn.get(o),
                      siblings=sorted(x[:-5] for x in os.listdir(os.path.dirname(fp)) if x.endswith('.lean') and x[:-5] != stem)))
    cnt['item'] += 1
for k, n in sorted(cnt.items()): print(f'{n:5d}  {k}')
items.sort(key=lambda i: i['path'])
for n, it in enumerate(items, 1): it['id'] = f'M-{n:03d}'
if '--dry' in sys.argv: raise SystemExit
pickle.dump(items, open(W2 + '/data/fileitems5.pkl', 'wb'))
brief = open(W2 + '/tool/filebrief5.md', encoding='utf-8').read()
npk = -(-len(items) // PER); per = -(-len(items) // npk)
for k in range(npk):
    its = items[k * per:(k + 1) * per]; pid = f'm-{k + 1:02d}'
    for ext in ('.md', '.ids'): assert not os.path.lexists(f'{W2}/fpackets/{pid}{ext}'), f'{pid}{ext} exists'
    out = [brief.replace('{PID}', pid).replace('{N}', str(len(its))).replace('{OUT}', f'{W2}/fout/{pid}.tsv')]
    for it in its:
        out.append(f"### {it['id']}  `{it['path'].replace('.', '/')}.lean`\n")
        out.append(f"- file: `{it['file']}` ({it['lines']} lines; the same file is in {len(it['projects'])} project(s); used by {it['nviews']} of the 56 proofs)")
        out.append(f"- present name: `{it['stem']}`")
        out.append(f"- the reviewer's objection: {it['objection']}")
        out.append(f"- the reviewer's proposal: `{it['proposal']}`" if it['proposal'] else "- the reviewer made no proposal")
        d = it['december']
        if d: out.append(f"- the December file-name review read this file: it {'kept the name' if d['decision'] == 'keep' else 'renamed it from `' + d['present_name'] + '` to `' + d['new_name'] + '`'}. Its contents sentence: {d['contents'][:300]}")
        if it['third']:
            out.append(f"- declarations of this file that the third pass read ({len(it['third'])}):")
            for r in it['third'][:8]:
                what = 'kept' if r['decision'] == 'keep' else f"renamed to `{r['new_name']}`"
                out.append(f"    - `{r['present_name']}`: {what}. {r['description'][:240]}")
            if len(it['third']) > 8: out.append(f"    - ... and {len(it['third']) - 8} more")
        sib = it['siblings']
        out.append(f"- other files of the directory ({len(sib)}): " + ', '.join(sib[:120]) + (' ...' if len(sib) > 120 else ''))
        out.append('')
    open(f'{W2}/fpackets/{pid}.md', 'w', encoding='utf-8').write('\n'.join(out) + '\n')
    open(f'{W2}/fpackets/{pid}.ids', 'w').write('\n'.join(i['id'] for i in its) + '\n')
    print(pid, len(its), 'files,', sum(i['lines'] for i in its), 'lines,', os.path.getsize(f'{W2}/fpackets/{pid}.md'), 'bytes')
