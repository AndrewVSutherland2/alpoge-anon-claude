"""Second extension of the third pass ("followers"): declarations outside the items so far that (a) have, word for word,
the text of an item the third pass renamed, whatever their own word, or (b) were named by the readers and checkers of
the first extension as built on a word that the pass replaced, or as carrying the same false word. Writes
data/items5y.pkl and the reading packets packets/j-NN.md (.keys, .keymap.tsv) after the last j packet. Removes nothing.
usage: packets5y.py [items per packet] [--dry]   (--dry: count the items and write nothing)"""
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
# (a) word-for-word copies of renamed items, whatever the copy's own word (texts of at least 80 characters: shorter
#     declarations agree by accident)
texts = collections.defaultdict(set)
for k, r in T.items():
    i = byk[k]
    if r['decision'] != 'rename' or i['release'] not in loc: continue
    t = raw(i['release'])
    if t and len(norm(t)) >= 80: texts[norm(t)].add(r['new_name'])
auto = {}
for o in loc:
    if o in item_rel or o not in cur: continue
    t = raw(o)
    if t and norm(t) in texts: auto[o] = sorted(texts[norm(t)])
bylast = collections.defaultdict(list)
for o, q in cur.items(): bylast[q.rpartition('.')[2]].append(o)
# (b) (word, a part of the present qualified name that must occur or None, why it was named)
SPEC = [('postCarrier_2', 'ValuationSubringMvPolynomial', 'a checker: built on `PostCarrier` of its namespace, which this pass renamed `LocalPlaceFacts`'),
 ('postCarrier_2', 'EffectiveWitnesses', 'built on the word `PostCarrier`, which this pass replaced in 18 of the 19 declarations it read'),
 ('exists_eventually_postCarrier', None, 'a reader: built on `PostCarrier` of the Parshin slope inequality, which this pass renamed `SlopeInequalitiesUpTo`'),
 ('boxConditionLeAck', None, 'a reader and a checker: the sibling of the renamed `fourTermHeightAlternative`; built on `BoxCondition`, which is now `IsExceptionalEighthPowers`'),
 ('boxConditionLeAck_2', None, 'as above'),
 ('mapDomainEqDegree', 'EffectiveElimination.Q.mapDomainEqDegree', 'a reader and a checker: the function x^(2^k) of namespace Q; its lemma `Q.IsLarge.mapDomainEqDegree` was kept only because this definition had not been read (the lemma will follow the name you give)'),
 ('smulLogbPrime', 'BoundedWeight', 'a checker: a name built on `logbPrime`, the false word of items this pass renamed (`roundUp`; `roundingDeficit` was suggested for this one)'),
 ('measurableLogbPrime', 'BoundedWeight', 'as above'),
 ('logDetGtPts', 'PureShimuraBounds', 'a checker: built on `pts`, which this pass renamed `periodPoints` in the Shimura namespaces'),
 ('GroundNumberFieldCondition', 'SiegelOptimalBounds.Y', 'a checker: the same false word as the PureShimuraBounds declaration that this pass renamed'),
 ('ackBound', 'GridTensorNetworks.AlgImpl', 'a reader: stands next to the renamed `labelCounts`; said to be falsely named'),
 ('MatrixDerivationCondition', 'PureShimuraBounds', 'a checker: equal by rfl to the published `PureShimuraBounds.Small` (src/Statements/ZilberPinkHeightsDefinitions.lean)'),
 ('finiteTypeSubalgebra', 'MilnorWood', 'a checker: the same false word as the FourTermEighthPowers theorem that this pass renamed')]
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
for o, names in sorted(auto.items()):
    add(o, 'the text of its declaration is word for word that of an item which the third pass renamed `' + '`, `'.join(names) + '`', names[0] if len(names) == 1 else '')
prev = ''
for w, hint, why in SPEC:
    for o in bylast.get(w, []):
        if hint is None or hint in cur[o]: add(o, 'named by ' + (why if why != 'as above' else prev), '')
    if why != 'as above': prev = why
L5 = sorted(items.values(), key=lambda i: (i['cur'].rpartition('.')[2].lower(), i['cur']))
assert len({i['key'] for i in L5}) == len(L5)
print('follower items:', len(L5), '| copies by text:', len(auto), '| by word:', collections.Counter(i['cur'].rpartition('.')[2] for i in L5).most_common(40))
if '--dry' in sys.argv: raise SystemExit
first = max(int(os.path.basename(f)[2:4]) for f in glob.glob(W2 + '/packets/j-[0-9][0-9].md')) + 1
BRIEF = open(W2 + '/tool/brief5.md', encoding='utf-8').read()
NOTE = '''
## These items are an extension

The items below are **not** in the outside reviewer's list. They are here because their text is word for word that of
an item that this pass has renamed, or because a reader or checker of this pass named them as built on a word that the
pass replaced, or as carrying the same false word as an item. So there is no reviewer's objection; "why it is here"
takes its place, and where a name is suggested it is the name the related item received. Decide each by the same rule,
from the code: a copy of a renamed item (the same statement) takes the same new name, unless that name is already
taken in its namespace; a name built on a replaced word takes the new word of what it is built on, if the declaration
really is about that object; anything else is kept if its name is true and renamed if it is false or misleading. Look
up the decisions already taken where you need them: `/home/claude/grh/levent/rename2/data/third-pass.tsv` (columns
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
pickle.dump(L5, open(W2 + '/data/items5y.pkl', 'wb'))
print('packets:', [(f'j-{pi:02d}', len(p)) for pi, p in enumerate(packets, first)])
