"""Extension of the third pass: declarations that are not in the outside review's list but are copies of an item the
third pass renamed (the same text, or the same text up to names), or that the readers and checkers of the third pass
named as carrying the same false word as an item or as a definition on which new names are built. Writes
data/items5x.pkl and the reading packets packets/j-NN.md (.keys, .keymap.tsv) after the last j packet. Removes nothing.
usage: packets5x.py [items per packet]"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
import csv, collections, re, glob
W2 = '/home/claude/grh/levent/rename2'; W1 = '/home/claude/grh/levent/rename'; P3 = '/home/claude/grh/levent/pr3review/mine'; WT = W2 + '/wt'
PER = int(sys.argv[1]) if len(sys.argv) > 1 else 55
PM = dict(l.rstrip('\n').split('\t') for l in open(WT + '/tools/projects.tsv', encoding='utf-8'))
L = pickle.load(open(W2 + '/data/items5.pkl', 'rb')); item_rel = {i['release'] for i in L}; item_keys = {i['key'] for i in L}
T = {r['key']: r for r in csv.DictReader(open(W2 + '/data/third-pass.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE)}
ren = {r['release_name']: r for r in csv.DictReader(open(WT + '/names/renames.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE)}
mp0 = pickle.load(open(W2 + '/trees/t22/.map.pkl', 'rb')); cur = pickle.load(open(W2 + '/data/curnames5.pkl', 'rb'))['cur']
loc = pickle.load(open(P3 + '/loc.pkl', 'rb')); auto = pickle.load(open(W2 + '/data/ext5-candidates.pkl', 'rb'))
L2 = pickle.load(open(W1 + '/data/layout2.pkl', 'rb'))['path']; LN = mp0['layout']['path']
now = {L2[o].replace('.', '/'): LN[o].replace('.', '/') for o in LN}
bylast = collections.defaultdict(list)
for o, q in cur.items(): bylast[q.rpartition('.')[2]].append(o)
# (word, part of the qualified name that must occur or None, why the readers named it)
SPEC = [('rootIff_3', None, 'a reader: the conditional root theorem behind a renamed unconditional one, or a structure field, with the same false word'),
 ('detIdentityLeM', None, 'as above'), ('cardEqGenus', None, 'as above'), ('existsSubalgebraDistCondition', None, 'as above'),
 ('subgroupIffMatrix', 'UseIterateAddApplyTheory', 'as above'), ('subgroupIffMatrix', 'EffectiveCaseTorsionCondition', 'as above'), ('sumIffAeval', 'Shimura', 'as above'),
 ('ArithmeticActionToGrpCondition_2', None, 'a checker: the Prop that a renamed theorem proves still has a machine name'),
 ('pts', 'Shimura', 'a reader: differs from the published `periodPoints`'), ('Eqv', 'Shimura', 'a reader: differs from the published `OrbitEquivalent`'),
 ('hasSumGtLocalBoxSumDefect', None, 'a reader: a private copy of a renamed item'), ('PrimePlaceCarrierCondition', None, 'a reader: the same false word "PlaceCarrier" as renamed items of the file'),
 ('PrimePlaceCarrierCondition_3', None, 'as above'), ('infinitePlaceHaveI', None, 'a reader: should match `binaryFormEliminationModPrime`'),
 ('computableCondition_74', None, 'a reader: states the same as the renamed `manyTermAbcWith_kappa40`'), ('computableCondition_142', None, 'a reader: states the same as the renamed `manyTermAbc_exists`'),
 ('coeffGt', 'LtImpl', 'two readers: should become `aPowerBase` to match `bPowerBase`'), ('supportMemIdeal', 'SaturatedFamily', 'two readers: the definition has a false name; `supportMemIdeal_mono` follows it'),
 ('subalgebraEnd_4', None, 'a reader: the product of shifts f(X+s); renamed items are named `productOfShifts...`'), ('evalDistinctElim', None, 'a reader: the matrix [t | -1]; new names avoid the word'),
 ('SubMatrixRelEqCases', None, 'readers: parallel structures; `EighthPowerSolution` was suggested, to pair with `SeventhPowerSolution`'),
 ('dEqAdd', 'LevelSeven', 'a reader: the LevelSeven copy of a renamed item'), ('algebraMapIdentity', 'LevelSeven', 'as above'), ('rangeEqTop', 'LevelSeven', 'as above'), ('algebraMapIff', 'LevelSeven', 'as above'),
 ('boxCondition_or_logHeight_le', None, 'a reader: built on `BoxCondition_2`, which is now `IsExceptionalEighthPowers`'), ('GenusBoxCondition', None, 'as above'),
 ('finrankBound', 'PointHyperplaneModel', 'two readers: the reindexing that the renamed `SpectralRepresentation.reindex` follows'),
 ('logbPrimeSmul', None, 'a reader: the logbPrime-based names carry the same false word as renamed items'), ('primeLogbPrime', None, 'as above'), ('measureLogbPrime', None, 'as above'), ('LogbPrimePrimeCondition', None, 'as above'),
 ('submoduleInProof_46', None, 'a reader: the sibling of the renamed `recOrZeroIndicator`'), ('subgroupEquivEval', None, 'a reader: copies of the renamed `countSatisfying`'),
 ('listHeightLog', None, 'two readers: identical to `listHeightLog_2` in the same namespace'), ('derivIdealSheafIterate_pow_le', None, 'readers: copies of renamed items in other projects and namespaces'),
 ('PostCarrier', None, 'a reader: a misnamed definition on which new names are still built'), ('xi2', None, 'as above'), ('existsMvPolynomialAeval', 'LevelReduction', 'a reader: a renamed lemma was named so as not to build on this false word'),
 ('existsSurjectiveMapRingHom', 'Shimura', 'a reader: published as `domain`'), ('ex_pairing_pi', None, 'a checker: should become `ex_kernelPairing_pi`'), ('siegelIdentity', 'AbelianHeights', 'a checker: a private copy of a renamed item'),
 ('ackBound', 'SiegelOptimalBounds', 'a checker: an identical copy of renamed lemmas under the same old names'), ('mvPolynomialOfNat', 'SiegelOptimalBounds', 'as above'), ('primrecGtFactorial', 'SiegelOptimalBounds', 'as above'),
 ('siegelGtMul', None, 'a checker: copies of an item, of which one was renamed and one kept'), ('toLexIdentity', 'KeepCondition', 'a checker: must move with the renamed `AnalyticInputs.toExistentialExponent`'),
 ('serreAndFreyMazurRatAbove', 'ToBlocksCondition', 'a checker: must follow the renamed namespace'), ('pow_mul_mem_of_le', None, 'a checker: copies in projects 03 and 08'), ('CondSuccCondition', 'PrimePowerModules', 'a reader: a machine word on which a proposal was built; needs its own reading')]
items = {}
def add(o, why, hint):
    if o in item_rel or o in items or o not in loc: return
    p, path, l0, l1, fin, kind = loc[o]; f = f"{WT}/projects/{PM[p]}/src/{now.get(path, path)}.lean"
    if not os.path.isfile(f): return
    key = 'decl:' + fin
    if key in item_keys: return
    how = ren[o]['basis'] if o in ren else 'Dictionary or scoped'
    items[o] = dict(key=key, release=o, kind=kind, cur=cur[o], places=[(f, l0, l1)], x=True,
                    rows=[dict(reason=why, suggested_identifier=(cur[o].rpartition('.')[0] + '.' + hint) if hint else '', branch_basis=how, review_group='Extension', action='')])
for o, (kind_, names) in sorted(auto.items()):
    add(o, ('the text of its declaration is word for word that of an item of the third pass with the same word, which was renamed `' if kind_ == 'exact copy' else 'its declaration has the same shape (the same text up to names) as an item of the third pass with the same word, which was renamed `') + '`, `'.join(names) + '`', names[0] if len(names) == 1 else '')
for w, hint, why in SPEC:
    last = why
    for o in bylast.get(w, []):
        if hint is None or hint in cur[o]: add(o, 'named by ' + (why if why != 'as above' else prev), '')
    if why != 'as above': prev = why
L5 = sorted(items.values(), key=lambda i: (i['cur'].rpartition('.')[2].lower(), i['cur']))
assert len({i['key'] for i in L5}) == len(L5)
first = max(int(os.path.basename(f)[2:4]) for f in glob.glob(W2 + '/packets/j-[0-9][0-9].md')) + 1
BRIEF = open(W2 + '/tool/brief5.md', encoding='utf-8').read()
NOTE = '''
## These items are an extension

The items below are **not** in the outside reviewer's list. They are here because they are copies of an item that this
pass has just renamed, or because a reader or checker of this pass named them as carrying the same false word as an
item, or as a definition on which new names are built. So there is no reviewer's objection; "why it is here" takes its
place, and where a name is suggested it is the name the related item received. Decide each by the same rule, from the
code: a copy of a renamed item (the same statement) takes the same new name; a dependent takes the new word of what it
depends on; anything else is kept if its name is true and renamed if it is false or misleading. Look up the decisions
already taken where you need them: `/home/claude/grh/levent/rename2/data/third-pass.tsv` (columns `key`,
`present_name`, `decision`, `new_name`, `description`, `present_qualified`; `grep -P "\\tOldWord\\t"`).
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
pickle.dump(L5, open(W2 + '/data/items5x.pkl', 'wb'))
print('extension items:', len(L5), '| packets:', [(f'j-{pi:02d}', len(p)) for pi, p in enumerate(packets, first)])
print('by word:', collections.Counter(i['cur'].rpartition('.')[2] for i in L5).most_common(40))
