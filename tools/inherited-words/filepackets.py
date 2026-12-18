"""File-name review (18 Dec 2026): packets for the files whose name is, or contains, a reviewed word that came from the
file's own code. Items: (A) the name is a reviewed word and no declaration of the file carries exactly that word (138),
(C) the name is a compound containing a reviewed word and no declaration or namespace of the file has the name (26).
Writes rename2/data/fileitems.pkl, rename2/fpackets/f-NN.md and .ids.   usage: filepackets.py [files per packet]"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from rename import Namer
W2 = '/home/claude/grh/levent/rename2'; WT = W2 + '/wt'
PER = int(sys.argv[1]) if len(sys.argv) > 1 else 21
T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb')); tab = T['tab']
L2 = pickle.load(open(WORK + '/data/layout2.pkl', 'rb')); path2 = L2['path']
L3 = pickle.load(open(W2 + '/data/layout3.pkl', 'rb')); path = L3['path']
mp_ = pickle.load(open(W2 + '/data/map-new.pkl', 'rb')); F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
pre_new = {k: (v[0] if isinstance(v, tuple) else v) for k, v in mp_['pre'].items()}
pre_old = {k: (v[0] if isinstance(v, tuple) else v) for k, v in F['pre'].items()}
Nn = Namer(pre_new, mp_['word']); No = Namer(pre_old, {})
dec = mp_['dec']; code2word, ev = load_ids()
inv = pickle.load(open(W2 + '/data/inventory.pkl', 'rb'))
AFF = {v['word']: v for v in inv['words'].values()}
def camel(w):
    parts = [p for p in re.split(r"[_']+", w) if p]
    s = ''.join(p[:1].upper() + p[1:] for p in parts)
    return re.sub(r'[^A-Za-z0-9]', '', s) or 'Module'
def strip(s): return (re.sub(r'\d+$', '', s) or s).lower()
def toks(s):
    s = re.sub(r"[_']+", ' ', s)
    return [t.lower() for t in re.findall(r'[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+', s)]
afft = {}
for w in sorted(AFF):
    t = tuple(x for x in toks(w) if not x.isdigit())
    if t: afft.setdefault(t, []).append(w)
maxlen = max(len(t) for t in afft)
def find(comp):
    t = [x for x in toks(comp) if not x.isdigit()]; hits = []
    for i in range(len(t)):
        for n in range(1, min(maxlen, len(t) - i) + 1):
            k = tuple(t[i:i + n])
            if k in afft: hits.append((k, n == len(t)))
    return hits
def trusted_old(n):
    w = n.rpartition('.')[2]; return n in pre_old or w not in ev
# (A) exactly the files that layout3.py left: the name is a reviewed word, the file is not named after a principal
# declaration whose name was chosen, and no declaration of the file carries exactly that word
affcamel = {camel(w).lower(): w for w in AFF}
LEFT = set()
for o, t in tab.items():
    cur = path2[o].split('.')[-1]; stem = re.sub(r'\d+$', '', cur) or cur; p = t['principal']
    if p and trusted_old(p) and not No.last(p).startswith('_') and len(camel(No.last(p))) >= 3: continue
    if p and p in pre_new and p not in pre_old and not Nn.last(p).startswith('_') and len(camel(Nn.last(p))) >= 3: continue
    if stem.lower() in affcamel:
        w = affcamel[stem.lower()]
        if not [d for d in t['decls'] if d.rpartition('.')[2].lower() == w.lower()]: LEFT.add(o)
print('files left by layout3:', len(LEFT))
# the six declarations in files no proof imports, and their files, go to their own packet
SIX = {'P.ArtinLFunctions.ArtinHolomorphy.ArtinLSeries', 'P.ArtinLFunctions.ArtinHolomorphy.ArtinLSeriesClosed',
       'P.ArtinLFunctions.ArtinHolomorphy.DeductionArtinLSeries', 'P.ArtinLFunctions.GaloisRepresentations.ArtinLSeriesUniv',
       'P.ArtinLFunctions.GaloisRepresentations.Isomorphic', 'P.ClassFieldTheory.KummerIndexBounds.AbcAndLogarithmicRadicalBoundIff'}
items = []; cnt = collections.Counter()
for o, p in sorted(path.items(), key=lambda x: x[1]):
    stem = p.split('.')[-1]; h = find(stem)
    if not h: continue
    t = tab[o]
    if p in SIX: cnt['file of one of the six declarations in unimported files (own packet)'] += 1; continue
    exact = [k for k, e in h if e]
    # what the file's own declarations and namespaces are called now
    S = set()
    for d in t['decls']:
        nm = camel(Nn.last(d)); S.add(strip(nm)); par = d.rpartition('.')[0]
        if par: S.add(strip(camel(Nn.last(par)) + nm)); S.add(strip(camel(Nn.last(par))))
    pr = sorted(t['paths'])[0]
    fp = f"{WT}/projects/{PD[pr]}/src/{p.replace('.', '/')}.lean"
    assert os.path.exists(fp), fp
    txt = open(fp, encoding='utf-8').read()
    if o in LEFT: cls = 'A'
    elif exact: cnt['exact word, named after a declaration of the file (not an item)'] += 1; continue
    elif strip(stem) in S: cnt['compound, a declaration or namespace of the file has the name (not an item)'] += 1; continue
    else: cls = 'C'
    base = re.sub(r'\d+$', '', stem) or stem
    # identifiers in the file text that are the file's word (any number)
    pat = re.compile(r"(?<![A-Za-z0-9_.'])(?:[A-Za-z0-9_']+\.)*(" + re.escape(base[:1].lower() + base[1:]) + '|' + re.escape(base) + r")(_\d+)?(?![A-Za-z0-9_'])")
    found = collections.Counter(m.group(1) + (m.group(2) or '') for m in pat.finditer(txt))
    revd = [dec[d] for d in t['decls'] if d in dec]
    wl = sorted({w for k, e in h for w in afft[k]})
    items.append(dict(o=o, path=p, cls=cls, file=fp, project=pr, projects=sorted(t['paths']), nviews=t['nviews'], lines=txt.count('\n') + 1,
                      ndecls=len(t['decls']), words=wl, found=dict(found), reviewed=revd, stem=stem,
                      siblings=sorted(x[:-5] for x in os.listdir(os.path.dirname(fp)) if x.endswith('.lean') and x[:-5] != stem)))
    cnt['item ' + cls] += 1
for k, n in sorted(cnt.items()): print(f'{n:5d}  {k}')
items.sort(key=lambda i: i['path'])
for n, it in enumerate(items, 1): it['id'] = f'F-{n:03d}'
pickle.dump(items, open(W2 + '/data/fileitems.pkl', 'wb'))
brief = open(W2 + '/tool/filebrief.md', encoding='utf-8').read()
def wdesc(w):
    v = AFF[w]
    return f"`{w}` ({'written for one identified declaration' if v['cls'] == 'A' else 'machine-made, names a published result'})"
npk = -(-len(items) // PER); per = -(-len(items) // npk)
for k in range(npk):
    its = items[k * per:(k + 1) * per]; pid = f'f-{k + 1:02d}'
    out = [brief.replace('{PID}', pid).replace('{N}', str(len(its))).replace('{OUT}', f'{W2}/fout/{pid}.tsv')]
    for it in its:
        out.append(f"### {it['id']}  `{it['path'].replace('.', '/')}.lean`\n")
        out.append(f"- file: `{it['file']}` ({it['lines']} lines; the same file is in {len(it['projects'])} project(s); used by {it['nviews']} of the 56 proofs)")
        bases = collections.defaultdict(list)
        for w in it['words']: bases[re.sub(r'_\d+$', '', w)].append(w)
        out.append(f"- present name: `{it['stem']}`; reviewed word(s) in it: " + ', '.join(
            wdesc(sorted(ws, key=len)[0]) + (f' and {len(ws) - 1} numbered variants of it' if len(ws) > 1 else '') for b_, ws in sorted(bases.items())))
        if it['found']:
            out.append('- identifiers in the file spelled like the file name: ' + ', '.join(f'`{a}` ({b}x)' for a, b in sorted(it['found'].items(), key=lambda x: -x[1])[:6]))
        else: out.append('- nothing in the file is spelled like the file name')
        rv = it['reviewed']
        if rv:
            out.append(f"- declarations of this file that the December review looked at ({len(rv)}):")
            for r in rv[:6]:
                what = 'kept' if r['new'] == r['cur'] else f"renamed to `{r['new']}`"
                out.append(f"    - `{r['cur']}`: {what}. {r['why'][:260]}")
            if len(rv) > 6: out.append(f"    - ... and {len(rv) - 6} more")
        sib = it['siblings']
        out.append(f"- other files of the directory ({len(sib)}): " + ', '.join(sib[:120]) + (' ...' if len(sib) > 120 else ''))
        out.append('')
    open(f'{W2}/fpackets/{pid}.md', 'w', encoding='utf-8').write('\n'.join(out) + '\n')
    open(f'{W2}/fpackets/{pid}.ids', 'w').write('\n'.join(i['id'] for i in its) + '\n')
    print(pid, len(its), 'files,', sum(i['lines'] for i in its), 'lines,', os.path.getsize(f'{W2}/fpackets/{pid}.md'), 'bytes')
