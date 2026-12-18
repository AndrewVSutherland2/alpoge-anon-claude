"""File names of the third pass, second part: the files that are still named after a declaration in them which the
third pass renamed (the name stayed behind), and that were not among the review's file findings. Found in the tree
with the third pass applied (the work tree must hold the tree of <tag>): a file is an item when its name, apart from a
trailing number, is the old word of a declaration of the file that the pass renamed.
Writes data/fileitems5b.pkl, fpackets/m-NN.md and .ids after the last m packet. Removes nothing.
usage: filepackets5b.py <tag> [files per packet] [--dry]"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
import csv, glob
W2 = '/home/claude/grh/levent/rename2'; WT = W2 + '/wt'
args = [x for x in sys.argv[1:] if x != '--dry']; TAG = args[0]; PER = int(args[1]) if len(args) > 1 else 25
tsv = lambda f: list(csv.DictReader(open(f, encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
a = pickle.load(open(W2 + '/trees/t22/.map.pkl', 'rb'))['layout']['path']          # the layout in which the items of the pass were listed
b = pickle.load(open(f'{W2}/trees/{TAG}/.map.pkl', 'rb'))['layout']['path']        # the layout of the tree in the work tree
tab = pickle.load(open(WORK + '/data/modtable.pkl', 'rb'))['tab']
T = tsv(W2 + '/data/third-pass.tsv'); fn5 = {r['release_module'] for r in tsv(W2 + '/data/file-names5.tsv')} if os.path.exists(W2 + '/data/file-names5.tsv') else set()
done = {i['o'] for i in pickle.load(open(W2 + '/data/fileitems5.pkl', 'rb'))}
items5 = []
for f in ('items5', 'items5x', 'items5y', 'items5z', 'items5w'): items5 += pickle.load(open(f'{W2}/data/{f}.pkl', 'rb'))
byk = {i['key']: i for i in items5}; inv = {p: o for o, p in a.items()}
def camel(w):
    parts = [p for p in re.split(r"[_']+", w) if p]
    return re.sub(r'[^A-Za-z0-9]', '', ''.join(p[:1].upper() + p[1:] for p in parts))
strip = lambda s: (re.sub(r'\d+$', '', s) or s).lower()
bymod = collections.defaultdict(list)
for r in T:
    for f, x, y in byk[r['key']]['places']:
        o = inv.get(f.split('/src/', 1)[1][:-5].replace('/', '.'))
        if o and r not in bymod[o]: bymod[o].append(r)
items = []
for o, rs in sorted(bymod.items(), key=lambda x: b[x[0]]):
    stem = b[o].rpartition('.')[2]
    same = [r for r in rs if r['decision'] == 'rename' and strip(stem) == strip(camel(r['present_name']))]
    if not same or o in done or o in fn5: continue
    pr = sorted(tab[o]['paths'])[0]; fp = f"{WT}/projects/{PD[pr]}/src/{b[o].replace('.', '/')}.lean"
    assert os.path.exists(fp), fp
    txt = open(fp, encoding='utf-8').read()
    items.append(dict(o=o, path=b[o], file=fp, project=pr, projects=sorted(tab[o]['paths']), nviews=tab[o]['nviews'], lines=txt.count('\n') + 1, stem=stem,
                      objection='the file is named after `' + same[0]['present_name'] + '`, a declaration of the file that the third pass renamed `' + '`, `'.join(sorted({r['new_name'] for r in same}))
                                + '`; no reviewer listed this file, and its name was not read after that renaming', proposal='', third=rs, december=None,
                      siblings=sorted(x[:-5] for x in os.listdir(os.path.dirname(fp)) if x.endswith('.lean') and x[:-5] != stem)))
first_id = len(done) + 1
for n, it in enumerate(items, first_id): it['id'] = f'M-{n:03d}'
print('files whose name stayed behind:', len(items), [i['stem'] for i in items][:40])
if '--dry' in sys.argv: raise SystemExit
pickle.dump(items, open(W2 + '/data/fileitems5b.pkl', 'wb'))
brief = open(W2 + '/tool/filebrief5.md', encoding='utf-8').read()
brief = brief.replace("- the reviewer's objection", "- why it is here")
firstp = max(int(os.path.basename(f)[2:4]) for f in glob.glob(W2 + '/fpackets/m-[0-9][0-9].md')) + 1
npk = -(-len(items) // PER); per = -(-len(items) // npk)
for k in range(npk):
    its = items[k * per:(k + 1) * per]; pid = f'm-{firstp + k:02d}'
    for ext in ('.md', '.ids'): assert not os.path.lexists(f'{W2}/fpackets/{pid}{ext}'), f'{pid}{ext} exists'
    out = [brief.replace('{PID}', pid).replace('{N}', str(len(its))).replace('{OUT}', f'{W2}/fout/{pid}.tsv')]
    out.append('''**The files of this packet were not in the reviewer's list.** Each is here because it is still named after a
declaration of the file that the third pass has renamed: the declaration has its new name in the tree you read, and
the file name stayed behind. So there is no reviewer's objection and no proposal; "why it is here" takes their place.
The tree you read now has all the names of the third pass, and `names/renames.tsv` lists them (basis `Third review,
renamed` or `Third review, kept`). Decide as for any other file: keep the name if it is still true of what the file
contains; otherwise name the file after its main declaration, if that declaration's name was chosen by a reader, or
after what its declarations have in common.
''')
    for it in its:
        out.append(f"### {it['id']}  `{it['path'].replace('.', '/')}.lean`\n")
        out.append(f"- file: `{it['file']}` ({it['lines']} lines; the same file is in {len(it['projects'])} project(s); used by {it['nviews']} of the 56 proofs)")
        out.append(f"- present name: `{it['stem']}`")
        out.append(f"- why it is here: {it['objection']}")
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
