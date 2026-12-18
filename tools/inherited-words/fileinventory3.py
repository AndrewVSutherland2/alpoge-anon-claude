"""File names of the kind read on 18 Dec that no reader has read: the inventory.

The file-name review of 18 Dec took the files that layout3.py had left, and layout3.py counts a file word as affected
only if it is a word of the first inventory (17 Dec). The declaration pass that followed read 1,941 further words
(machine-made names that mention a published result or one of the 480 identified words), and the files named with
such words were never listed. This inventory is taken from the tree as it is now. A file is an item when
 - its name mentions a published result or one of the 480 identified words (the criterion of inventory3.py, applied
   to the file name),
 - it was not read in the file-name review (data/file-names.tsv), and
 - no declaration or namespace of the file, under its present name, has the file's name (up to a number) with a name
   that was itself read or chosen: such a file follows a name that a reader has judged.
Writes data/fileitems3.pkl; with --packets also fpackets/g-NN.md.   usage: fileinventory3.py [--packets [files per packet]]"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from rename import Namer
import csv, io, subprocess
W2 = '/home/claude/grh/levent/rename2'; WT = W2 + '/wt'; R = '/home/claude/alpoge-lean-readable'
T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb')); tab = T['tab']
path = pickle.load(open(W2 + '/data/layout4.pkl', 'rb'))['path']
mp_ = pickle.load(open(W2 + '/data/map-new.pkl', 'rb')); F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
pre_new = {k: (v[0] if isinstance(v, tuple) else v) for k, v in mp_['pre'].items()}
pre_old = {k: (v[0] if isinstance(v, tuple) else v) for k, v in F['pre'].items()}
Nn = Namer(pre_new, mp_['word']); dec = mp_['dec']; code2word, ev = load_ids()
FN = {r['release_module']: r for r in csv.DictReader(open(W2 + '/data/file-names.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE)}
# the criterion of inventory3.py
s = subprocess.run(['git', '-C', R, 'show', 'single-final:names/identifiers.tsv'], check=True, capture_output=True).stdout.decode('utf-8')
ident = {r['original']: (r['readable'], r['evidence']) for r in csv.DictReader(io.StringIO(s, newline=''), delimiter='\t', quoting=csv.QUOTE_NONE)}
src = open(W2 + '/tool/inventory.py').read(); ROOTS = eval(re.search(r'ROOTS=(\{.*?\})', src, re.S).group(1))
SPECIAL = ('published equality', 'published target', 'reviewed definition', 'published theorem type')
def tl(w): return [t.lower() for t in re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+", re.sub(r"[_'\d]+", ' ', w))]
Abase = {}
for c, (w, e) in ident.items():
    if e in SPECIAL:
        t = tuple(tl(w))
        if t: Abase.setdefault(t, w)
maxlen = max(map(len, Abase))
def hasA(w):
    t = tl(w)
    for i in range(len(t)):
        for n in range(1, min(maxlen, len(t) - i) + 1):
            k = tuple(t[i:i + n])
            if k in Abase and (n >= 2 or len(t) == 1): return Abase[k]
    return None
def mention(w):
    root = sorted(set(tl(w)) & ROOTS); a = hasA(w)
    return (root, a) if (root or a) else None
def camel(w):
    parts = [p for p in re.split(r"[_']+", w) if p]
    return re.sub(r'[^A-Za-z0-9]', '', ''.join(p[:1].upper() + p[1:] for p in parts)) or 'Module'
def strip(x): return (re.sub(r'\d+$', '', x) or x).lower()
def judged(d):
    """whether the present name of the declaration or namespace d was read or chosen by a reader, or is a plain word"""
    return d in dec or d in pre_old or d.rpartition('.')[2] not in ev
items = []; cnt = collections.Counter()
for o, p in sorted(path.items(), key=lambda x: x[1]):
    stem = p.split('.')[-1]; m = mention(stem)
    if not m: continue
    cnt['file names that mention a published result or one of the 480 words'] += 1
    if o in FN: cnt['  read in the file-name review of 18 Dec'] += 1; continue
    t = tab[o]; expl = []
    for d in t['decls']:
        nm = camel(Nn.last(d)); par = d.rpartition('.')[0]
        if strip(nm) == strip(stem): expl.append(d)
        elif par and strip(camel(Nn.last(par)) + nm) == strip(stem): expl.append(d)
        elif par and strip(camel(Nn.last(par))) == strip(stem): expl.append(par)
    if expl and all(judged(d) for d in expl): cnt['  named after a declaration or namespace of the file whose name was read or chosen'] += 1; continue
    pr = sorted(t['paths'])[0]; fp = f"{WT}/projects/{PD[pr]}/src/{p.replace('.', '/')}.lean"; assert os.path.exists(fp), fp
    txt = open(fp, encoding='utf-8').read()
    base = re.sub(r'\d+$', '', stem) or stem
    pat = re.compile(r"(?<![A-Za-z0-9_.'])(?:[A-Za-z0-9_']+\.)*(" + re.escape(base[:1].lower() + base[1:]) + '|' + re.escape(base) + r")(_\d+)?(?![A-Za-z0-9_'])")
    found = collections.Counter(mm.group(1) + (mm.group(2) or '') for mm in pat.finditer(txt))
    cls = 'unread declaration of that name' if expl else 'no declaration of that name'
    cnt['  ITEM: ' + cls] += 1
    items.append(dict(o=o, path=p, cls=cls, file=fp, project=pr, projects=sorted(t['paths']), nviews=t['nviews'], lines=txt.count('\n') + 1,
                      ndecls=len(t['decls']), roots=m[0], word=m[1], found=dict(found), stem=stem, unread=[Nn.last(d) for d in expl if not judged(d)],
                      reviewed=[dec[d] for d in t['decls'] if d in dec],
                      siblings=sorted(x[:-5] for x in os.listdir(os.path.dirname(fp)) if x.endswith('.lean') and x[:-5] != stem)))
for k, n in cnt.items(): print(f'{n:5d}  {k}')
items.sort(key=lambda i: i['path'])
for n, it in enumerate(items, 1): it['id'] = f'G-{n:03d}'
pickle.dump(items, open(W2 + '/data/fileitems3.pkl', 'wb'))
print('items:', len(items), '| lines to read:', sum(i['lines'] for i in items), '| by root:', collections.Counter(r for i in items for r in i['roots']).most_common(12))
print('with one of the 480 words and no root:', sum(1 for i in items if not i['roots']), '| examples:', [i['stem'] for i in items if not i['roots']][:12])
print('items whose file holds an unread declaration of that name:', [(i['stem'], i['unread']) for i in items if i['unread']][:12])

if '--packets' in sys.argv:
    k0 = sys.argv.index('--packets'); PER = int(sys.argv[k0 + 1]) if len(sys.argv) > k0 + 1 else 20
    brief = open(W2 + '/tool/filebrief3.md', encoding='utf-8').read()
    npk = -(-len(items) // PER); per = -(-len(items) // npk)
    for k in range(npk):
        its = items[k * per:(k + 1) * per]; pid = f'g-{k + 1:02d}'
        out = [brief.replace('{PID}', pid).replace('{N}', str(len(its))).replace('{OUT}', f'{W2}/fout/{pid}.tsv')]
        for it in its:
            out.append(f"### {it['id']}  `{it['path'].replace('.', '/')}.lean`\n")
            out.append(f"- file: `{it['file']}` ({it['lines']} lines; the same file is in {len(it['projects'])} project(s); used by {it['nviews']} of the 56 proofs)")
            what = []
            if it['roots']: what.append('the published-result word(s) ' + ', '.join(f'`{r}`' for r in it['roots']))
            if it['word']: what.append(f"the reviewed word `{it['word']}`")
            out.append(f"- present name: `{it['stem']}`; it mentions " + ' and '.join(what))
            if it['found']:
                out.append('- identifiers in the file spelled like the file name: ' + ', '.join(f'`{a}` ({b}x)' for a, b in sorted(it['found'].items(), key=lambda x: -x[1])[:6]))
            else: out.append('- nothing in the file is spelled like the file name')
            if it['unread']: out.append('- a declaration of the file has this name and has not been read by anyone: ' + ', '.join(f'`{u}`' for u in it['unread']))
            rv = it['reviewed']
            if rv:
                out.append(f"- declarations of this file that the review of 17 and 18 December looked at ({len(rv)}):")
                for r in rv[:8]:
                    how = 'kept' if r['new'] == r['cur'] else f"renamed to `{r['new']}`"
                    out.append(f"    - `{r['cur']}`: {how}. {r['why'][:260]}")
                if len(rv) > 8: out.append(f"    - ... and {len(rv) - 8} more")
            sib = it['siblings']
            out.append(f"- other files of the directory ({len(sib)}): " + ', '.join(sib[:120]) + (' ...' if len(sib) > 120 else ''))
            out.append('')
        open(f'{W2}/fpackets/{pid}.md', 'w', encoding='utf-8').write('\n'.join(out) + '\n')
        open(f'{W2}/fpackets/{pid}.ids', 'w').write('\n'.join(i['id'] for i in its) + '\n')
        print(pid, len(its), 'files,', sum(i['lines'] for i in its), 'lines,', os.path.getsize(f'{W2}/fpackets/{pid}.md'), 'bytes')
