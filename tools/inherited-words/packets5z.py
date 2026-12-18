"""Third extension of the third pass: the declarations that edits/EDITS.md cites by their readable names (the edited
theorems and the functions their descriptions mention). These names stand in the headings of a document of the
repository, and none of them had been read. Writes data/items5z.pkl and the reading packet packets/j-NN.md (.keys,
.keymap.tsv) after the last j packet. Removes nothing.   usage: packets5z.py [items per packet] [--dry]"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
import csv, collections, re, glob
W2 = '/home/claude/grh/levent/rename2'; W1 = '/home/claude/grh/levent/rename'; P3 = '/home/claude/grh/levent/pr3review/mine'; WT = W2 + '/wt'
_a = [x for x in sys.argv[1:] if x != '--dry']; PER = int(_a[0]) if _a else 55
PM = dict(l.rstrip('\n').split('\t') for l in open(WT + '/tools/projects.tsv', encoding='utf-8'))
L = pickle.load(open(W2 + '/data/items5.pkl', 'rb')) + pickle.load(open(W2 + '/data/items5x.pkl', 'rb'))
item_rel = {i['release'] for i in L}; item_keys = {i['key'] for i in L}; byk = {i['key']: i for i in L}
T = {r['key']: r for r in csv.DictReader(open(W2 + '/data/third-pass.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE)}
ren = {r['release_name']: r for r in csv.DictReader(open(WT + '/names/renames.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE)}
mp0 = pickle.load(open(W2 + '/trees/t22/.map.pkl', 'rb')); cur = pickle.load(open(W2 + '/data/curnames5.pkl', 'rb'))['cur']
loc = pickle.load(open(P3 + '/loc.pkl', 'rb'))
L2 = pickle.load(open(W1 + '/data/layout2.pkl', 'rb'))['path']; LN = mp0['layout']['path']
now = {L2[o].replace('.', '/'): LN[o].replace('.', '/') for o in LN}
_files = {}
def path_of(o):
    p, path, l0, l1, fin, kind = loc[o]; return f"{WT}/projects/{PM[p]}/src/{now.get(path, path)}.lean"
def raw(o):
    f = path_of(o); l0, l1 = loc[o][2], loc[o][3]
    if f not in _files: _files[f] = open(f, encoding='utf-8').read().split('\n') if os.path.isfile(f) else None
    return None if _files[f] is None else '\n'.join(_files[f][l0 - 1:l1])
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
L += pickle.load(open(W2 + '/data/items5y.pkl', 'rb')); item_rel = {i['release'] for i in L}; item_keys = {i['key'] for i in L}
EDITS = open(WT + '/edits/EDITS.md', encoding='utf-8').read()
codes = sorted(set(re.findall(r"`((?:[A-Za-z]\w*\.)*[wv]\d{6}(?:\.[A-Za-z]\w*)*)`", EDITS)) | {'w456168', 'w496146'})
codes = [c for c in codes if not c.endswith(('.rec', '.localize'))]
want = {}                                          # release name -> the code as cited
for c in codes:
    if c in loc and c in cur: want[c] = c; continue
    cands = [o for o in loc if o in cur and (o.endswith('.' + c))]
    # a bare code: the declaration of that code in the namespace of one of the fully cited ones
    ns = {x.rpartition('.')[0] for x in codes if '.' in x}
    near = [o for o in cands if o.rpartition('.')[0] in ns or o.count('.') == 1]
    for o in (near or cands if len(near or cands) <= 2 else []): want[o] = c
    if not (near or cands) or len(near or cands) > 2: print('   not placed:', c, len(cands), [cur[o] for o in cands[:4]])
items = {}
def add(o, why, sug):
    if o in item_rel or o in items or o not in loc: return
    p, path, l0, l1, fin, kind = loc[o]; f = path_of(o)
    if not os.path.isfile(f): return
    key = 'decl:' + fin
    if key in item_keys: return
    how = ren[o]['basis'] if o in ren else 'Dictionary or scoped'
    items[o] = dict(key=key, release=o, kind=kind, cur=cur[o], places=[(f, l0, l1)], x=True,
                    rows=[dict(reason=why, suggested_identifier=(cur[o].rpartition('.')[0] + '.' + sug) if sug else '', branch_basis=how, review_group='Extension', action='')])
for o, c in sorted(want.items()):
    add(o, 'cited by name in edits/EDITS.md, the description of the twelve edits (release name `' + o + '`); its name is the dictionary word of its code and had not been read', '')
L5 = sorted(items.values(), key=lambda i: (i['cur'].rpartition('.')[2].lower(), i['cur']))
assert len({i['key'] for i in L5}) == len(L5)
print('items cited in EDITS.md:', len(L5), '| by word:', collections.Counter(i['cur'].rpartition('.')[2] for i in L5).most_common(40))
if '--dry' in sys.argv: raise SystemExit
first = max(int(os.path.basename(f)[2:4]) for f in glob.glob(W2 + '/packets/j-[0-9][0-9].md')) + 1
BRIEF = open(W2 + '/tool/brief5.md', encoding='utf-8').read()
NOTE = '''
## These items are an extension

The items below are **not** in the outside reviewer's list. They are the declarations that the repository's document
`edits/EDITS.md` cites by their readable names: the theorems whose proofs were edited for the independent checkers, and
the functions their descriptions mention. Each name is the dictionary's word for the declaration's code and has not
been read against the declaration; several of these words were found false wherever this pass did read them. So there
is no reviewer's objection; "why it is here" takes its place. Decide each by the same rule, from the code: keep a name
that is true of its declaration, however plain; rename one that is false or misleading. `/home/claude/grh/levent/rename2/wt/edits/EDITS.md`
describes what each of these declarations states (in the release's codes); you may use it to find your way, but decide
from the Lean source. The decisions already taken are in `/home/claude/grh/levent/rename2/data/third-pass.tsv` (columns
`key`, `present_name`, `decision`, `new_name`, `description`, `present_qualified`; `grep -P "\\tOldWord\\t"`).
'''
def md(n, i):
    r = i['rows'][0]; last = i['cur'].rpartition('.')[2]; sug = r['suggested_identifier'].rpartition('.')[2]
    HOW = {'Dictionary or scoped': "the dictionary's word for this code; nobody has read it against this declaration"}
    o = [f"### {n}. `{last}`  ({i['kind']})", '', f"- key: `{i['key']}`", f"- present qualified name: `{i['cur']}`"]
    for f, a, b in i['places']: o.append(f"- declared in `{f}`, line{'s ' + str(a) + '-' + str(b) if b > a else ' ' + str(a)}")
    o.append(f"- how the present name came about: {HOW.get(r['branch_basis'], 'row of names/renames.tsv with basis `' + r['branch_basis'] + '`')}")
    d = ren.get(i['release'])
    if d and d['description']: o.append(f"- the edition's description: {d['description']}")
    o.append(f"- why it is here: {r['reason']}")
    o.append(f"- suggested name: {'`' + sug + '`' if sug else 'none'}")
    return '\n'.join(o) + '\n'
packets = [L5[k:k + PER] for k in range(0, len(L5), PER)]
if len(packets) > 1 and len(packets[-1]) < PER // 3: packets[-2] += packets.pop()
for pi, pk in enumerate(packets, first):
    pid = f'j-{pi:02d}'
    for i in pk: i['pid'] = pid
    for ext in ('.md', '.keys', '.keymap.tsv'): assert not os.path.lexists(f'{W2}/packets/{pid}{ext}'), f'{pid}{ext} exists'
    with open(f'{W2}/packets/{pid}.md', 'w', encoding='utf-8') as f:
        b = BRIEF.replace('{PID}', pid).replace('{N}', str(len(pk))).replace('{OUT}', f'{W2}/out/{pid}.tsv').replace('{KEYS}', f'{W2}/packets/{pid}.keys')
        cut = b.index('## What is authentic'); f.write(b[:cut] + NOTE.lstrip('\n') + '\n' + b[cut:])
        f.write(f'\n## Items ({len(pk)})\n\n' + '\n'.join(md(n, i) for n, i in enumerate(pk, 1)))
    open(f'{W2}/packets/{pid}.keys', 'w', encoding='utf-8').write('\n'.join(i['key'] for i in pk) + '\n')
    open(f'{W2}/packets/{pid}.keymap.tsv', 'w', encoding='utf-8').write(''.join(f"{i['key']}\t{i['release']}\n" for i in pk))
pickle.dump(L5, open(W2 + '/data/items5z.pkl', 'wb'))
print('packets:', [(f'j-{pi:02d}', len(p)) for pi, p in enumerate(packets, first)])
