"""Packets for the second, independent check of the pass of 18 Dec 2026 (machine-made names that mention a published
result or an identified word): rename2/packets/c-NN.md from c-33 on, keys in c-NN.keys; output rename2/out/c-NN.tsv.
Items: the decisions of packets h-41.. (data/map-new.pkl: dec) and the names of the second reading (out/r-*.tsv) that
the reader now renames (data/reread-changes.tsv). Listed file by file, cut differently from the reading packets.
Removes nothing.   usage: checkpackets3.py [items per packet] [first number]"""
import pickle, csv, collections, re, os, glob, sys
R='/home/claude/alpoge-lean-readable'; W2='/home/claude/grh/levent/rename2'; W1='/home/claude/grh/levent/rename'; WT=W2+'/wt'
P3='/home/claude/grh/levent/pr3review/mine'
PM=dict(l.rstrip('\n').split('\t') for l in open(R+'/tools/projects.tsv',encoding='utf-8'))
inv=pickle.load(open(W2+'/data/inventory.pkl','rb')); I3=pickle.load(open(W2+'/data/inventory3.pkl','rb')); F=pickle.load(open(W2+'/data/fields.pkl','rb'))
loc=pickle.load(open(P3+'/loc.pkl','rb')); mp=pickle.load(open(W2+'/data/map-new.pkl','rb')); dec=mp['dec']
L2=pickle.load(open(W1+'/data/layout2.pkl','rb'))['path']; L3=pickle.load(open(W2+'/data/layout3.pkl','rb'))['path']
now={L2[o].replace('.','/'):L3[o].replace('.','/') for o in L3}
def absf(p,path):
    f=f"{WT}/projects/{PM[p]}/src/{now.get(path,path)}.lean"; assert os.path.exists(f),f; return f
kids=collections.defaultdict(list)
for o,l in loc.items():
    ps=o.split('.')
    for k in range(1,len(ps)): kids['.'.join(ps[:k])].append(o)
where={}; kindof={}; nproj={}; pos={}
for i in inv['items']+I3['items']:
    key=('ns:' if not i['leaf'] else 'decl:')+i['final']
    if i['leaf']:
        if not i['loc']: continue
        p,path,l0,l1,fin,kind=i['loc']; where[key]=f"`{absf(p,path)}` lines {l0}-{l1}"; pos[key]=(0,path,l0)
    else:
        fc=collections.Counter((loc[o][0],loc[o][1]) for o in kids.get(i['release'],[]))
        where[key]='namespace; main files: '+'; '.join(f"`{absf(p,path)}` ({c})" for (p,path),c in fc.most_common(3)); pos[key]=(1,'~',0)
    kindof[key]=i['kind']; nproj[key]=len(i['projects'])
for (s,f,projs,m,r) in F['hits']+[(x['struct'],x['field'],x['projects'],x['module'],x['range']) for x in I3['fields']]:
    key=f'field:{s}.{f}'; ln=f" lines {r[0]+1}-{r[2]+1}" if r else ''
    where[key]=f"`{absf(projs[0],m.replace('.','/'))}`{ln} (the structure)"; kindof[key]='field'; nproj[key]=len(projs); pos[key]=(0,m.replace('.','/'),r[0] if r else 0)
HEAD = '''# Second check of a naming review: {TITLE}

A readable edition of a large Lean 4 development (formal proofs in Diophantine geometry and analytic number theory by
L. Alpöge and collaborators) is published. The authors released the source with every identifier word replaced by a
code; a code stands for a *spelling*, and the readable edition replaced each code by ONE word everywhere. Some of those
words were written for one particular declaration, and every other declaration with the same code carries the word
too, whether or not it fits. Those words were reviewed on 17 December. This packet belongs to a further pass, over
**machine-made names that mention a published result or notion** (abc, Roth, Szpiro, Lang, Siegel, Artin L-series,
Dedekind zeta, ...) **or one of the edition's identified words** (`SubmoduleSystem`, `comapSubmodule`,
`RelativeInequalityAt`, `IsomorphicImpl`, ...). A program built these names from one declaration's signature or
from the namespace it sits in, so many mentions are empty: `artinLSeries_8 (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉` is the
ceiling of a quotient in a namespace called `ArtinLSeries`. A first reader went through every such name and decided,
item by item, either to **keep** it or to **rename** the item from what its Lean code says, and wrote a one-line
description.

**Your job is to check each of these {N} decisions independently against the Lean source**: the decision, the name and
the description. The names will be published and cited; a first check of an earlier batch found many descriptions
wrong or imprecise (a hypothesis left out, "exactly" where the source has "at most", a stronger or weaker statement
than the Lean one). Assume nothing until you have read the code.

## What to check for each item

1. **The decision.** The rule is strict: a name may mention a published result, a notion or an identified word only
   if the item is *about* it. Either it states or proves that result or a named part, case or step of it whose
   statement visibly concerns it; or it is a definition, bound, identity or lemma about that very object, which then
   occurs in its statement (a property of Artin L-series, of the Dedekind zeta function, of the height
   `AbcStatement.ht`, of a `SubmoduleSystem`, of Siegel's upper half space). It is NOT enough that the item lies in a
   namespace, project, directory or file called after the result, or is used somewhere in its proof, or has a
   hypothesis that only restricts a variable to the object (`τ` in Siegel's upper half space): ask what the
   conclusion or the defined thing is about. A kept name whose mention is not justified in this sense should have
   been renamed; a renamed item whose old name was justified should have been kept. A kept name stays exactly as it
   is, however bland its other parts (`_12`, `Condition`, `Identity`, `Impl`); `Impl` on a word from the published
   statements only marks an internal counterpart. Parallel copies (the same statement in another namespace or
   project) must have the same decision and name.
2. **The name** of a renamed item. It must state what the Lean code is, without attaching a classical name the code
   does not visibly bear, and follow Mathlib's conventions: `UpperCamelCase` for structures, classes, inductive types,
   type-valued definitions, `Prop`-valued definitions and predicates, and namespaces; `lowerCamelCase` for definitions
   that return data (numbers, sets, subrings, subgroups, functions, elements) and for data fields; `snake_case`
   statement names for theorems, lemmas and proof-valued fields. No numeric suffix and no `Impl`/`InProof`/`Data`/
   `Condition`/`Theory` padding. It must not equal the name of another declaration in the same namespace. Do not
   replace a good name by one you merely prefer: propose another name only where the given one is false, misleading,
   breaks a convention or clashes.
3. **The description.** One or two sentences that are true of the code as written: hypotheses included whenever
   leaving them out would make the sentence false; "at most", "at least", "some", "every" as the source has them.
   Prefer saying less to saying something unverified.

## Rulings on recurring cases

The first readers worked on separate packets and did not see each other's choices. Items here are grouped by word
family and sorted by word, so related items sit together. Apply these rulings; they settle the differences.

1. **Parallel copies.** The same statement in another namespace or project (or the same definition under two
   machine-made words) must end with the same decision and the same name. Where first readers differ, choose the
   one name that is true of every copy, in the vocabulary of the reader-chosen names (`renames.tsv`) and of the
   published statements, and give it to all copies (verdict `name` on the rows that change; say "aligned with
   <key>" in `note`). Names in different namespaces may coincide.
2. **Dependent names.** When a definition is renamed, a lemma that is about it follows its new name rather than
   its old word or a third word: if `siegel_2` becomes `thetaConstantCone`, the lemmas about that cone are named
   with `thetaConstantCone`, not with `Siegel` and not with another reader's `universalThetaCone` for the same
   object. Settle one name per object across the packet and say so in `note`. A new name must not be built on
   the misleading machine-made word of another item of this pass.
3. **Roth, Ridout, subspace theorem.** These are three published results (`statements/EffectiveRoth.lean`,
   `EffectiveRidout.lean`, `EffectiveSubspace.lean`). "Roth" is justified only for Roth's theorem itself and
   statements of its approximation shape. Subspace-theorem statements and steps use the published subspace
   vocabulary (`singleBound`, `exists_hyperplane_of_singleBound`, `affineHeight`, `formHeight`, `listHeight`,
   `leftHandSide`, `Frames`); Ridout statements use `RidoutBound`/`RidoutWith`; constants, weights, exponent sets,
   coordinate rings and inequalities between constants are named for what they are. The namespace
   `Arithmetic.Roth` justifies nothing.
4. **abc.** A name may keep `abcStatement…`/`AbcStatement…` when the statement is about a published `AbcStatement`
   object that occurs in it (the height `AbcStatement.ht`, `naturalRadical`, `logarithmicRadical`, `tower`,
   `Pair`, `RelativeInequalityAt`, `NaturalInequalityAt`, `SharpInequalityAt`), and a definition or theorem of the
   form "the abc statement implies X" may keep a name that mentions abc. An item where such an object only
   appears in a hypothesis on the way to something else, or not at all, is renamed.
5. **Siegel.** Kept only where Siegel's upper half space itself is in the conclusion or is the defined object
   (membership, openness, convexity, reduction, the action on it), or for Siegel's theorem on integral points.
   Statements about theta functions, theta constants, the theta map or their relations, with `τ` merely in Siegel
   space, are named for the theta object.
6. **Submodule systems.** `submoduleSystem…`, `comapSubmodule…`, `productSubmodules…`, `directSumSubmodules…` are
   justified for statements about the distinguished subspaces of a `SubmoduleSystem` (`Sub.map`, `Sub.comap`,
   `Sub.pi`, `Sub.directSum`, `GeneratedBy`, rank, homs between systems). Where the "comap", "pi" or "product" is
   that of another structure (families, planar tensor data, profiles), or the submodule system is only the
   ambient type, the item is renamed.
7. **Artin L-series, Dedekind zeta, Lang, Szpiro, Mordell, Skolem.** Justified only for statements about that
   very object or result (an Artin L-series or its logarithm, `dedekindZeta`, a bound of the published
   `LangBound`/`LangVojtaWith` shape, a Szpiro-type inequality or `szpiroIndex`, the published Skolem objects).
   Project 14's namespace `ArtinLSeries` justifies nothing.
8. **Uniqueness lemmas** that carried `isomorphicImpl` are `unique` (or `left_unique`/`right_unique`/`…_unique`
   where the plain name would be ambiguous in that namespace).
9. A kept name stays exactly as it is. Do not turn a justified keep into a rename because a clearer name exists.
10. **No renames for convention.** A first reader's rename that only removes a suffix (`Impl`, `InProof`, a
   number), tidies a style, or makes a namespace of the proof files (`…Proof…`, `definitionsAgree…`,
   `…IffRoot…`, `…EqRoot…`) follow its siblings is reverted to the old name (verdict `name`, giving the old
   word), unless the old name mentions something the item is not about. `isClosedImpl` for a topological
   `IsClosed` fact is a real case for renaming (the word was written for another notion); `IsomorphicImpl` for a
   genuine isomorphism is not.
11. New names: no trailing `'`, no numeric suffix; where a namespace already has the natural name, choose a more
   specific one.

## How to read the source

- Read-only tree: `/home/claude/grh/levent/rename2/wt/projects/<project>/src/...`. Each item gives an absolute path and
  lines (for a field: of its structure; for a namespace: its main files). The tree shows the names before this pass: the
  decisions are not applied yet. Keys are names of the edition of 16 December; a namespace in a key may since have
  been renamed, so the file shows the present spelling. Read the item and as much of what it uses as you need (`sed -n 'A,Bp' file`, `grep`);
  do not print whole large files.
- Authentic words: anything from Mathlib; **plain words** the release never coded (test with
  `python3 /home/claude/grh/levent/rename/tool/isplain.py word1 word2`); the names chosen by readers so far (5,106 rows),
  `/home/claude/grh/levent/rename2/wt/names/renames.tsv` (grep it, do not read it whole); and the published statements
  `/home/claude/grh/levent/rename2/wt/statements/*.lean`. Every other coded word may be wrong in the same way: do not
  rely on the names of the declarations you meet while reading.
- The same declaration can exist in several projects; where an item is in more than one, the copies are normally
  identical. Say so in `note` if you find they are not.
- Do not modify anything under `/home/claude/grh/levent/rename2/wt`, do not run `git`, `lake` or `lean`, never delete
  files, and write nothing except your one output file (scratch files, if you need any, go in `{SCRATCH}`, which you
  create and which is yours alone).

## What to write

One file, `{OUT}`, tab-separated, with this header and one row per item:

```
key	verdict	name	description	note
```

- `key`: exactly as given (also listed one per line in `{KEYS}`).
- `verdict`: `ok` (decision, name and description stand; you may still tidy the description), `description` (only the
  description needed correcting), `name` (you give a different name: the first reader's is false, misleading,
  unconventional or clashing, or a kept word is false of the item, or a renamed item's old word was in fact true and
  should be kept), or `unsure` (say why in `note`).
- `name`: the last component to publish. Repeat the first reader's name unless your verdict is `name`. To say that an
  item should keep its old word, give the old word.
- `description`: the description to publish (about 400 characters at most; plain mathematical prose; no remarks about
  the naming process; do not mention machine-made names of other declarations where you can describe the thing).
- `note`: empty, or what a maintainer should know: why you changed a name, a declaration that differs between
  projects, a sibling that should be renamed with this one, why you are unsure.

No tabs or newlines inside a field. When you are done, check that your file has the header and exactly one row per
key, then reply with a short summary: how many `ok`, `description`, `name`, `unsure`; every name you changed with a
one-line reason; and anything else a careful reader should know.

## Items
'''
def item_md(d):
    k=d['key']; kept=d['new']==d['cur']
    s=f"\n- key `{k}`\n  - {kindof.get(k,d['kind'])}; in {nproj.get(k,'?')} of 15 projects; where: {where.get(k,'(see its structure)')}\n"
    s+=f"  - first reader: **{'kept' if kept else 'renamed'}**" + ('' if kept else f" to `{d['new']}`") + f" (confidence {d['conf'] or 'not given'})\n"
    s+=f"  - draft description: {d['why']}"
    if d.get('note'): s+=f"\n  - note: {d['note']}"
    return s
NEW={f'h-{n:02d}' for n in range(41,100)}
items=[dict(d) for d in dec.values() if d.get('pid') in NEW]
rc=W2+'/data/reread-changes.tsv'
if os.path.exists(rc):
    bykey={d['key']:d for d in dec.values()}
    for r in csv.DictReader(open(rc,encoding='utf-8',newline=''),delimiter='\t',quoting=csv.QUOTE_NONE):
        d=dict(bykey[r['key']]); d['new']=r['new_name']; d['conf']=r['confidence']; d['why']=r['reason']
        d['note']='read on 17 December and kept then; a second reading under the present rule renames it'; items.append(d)
# by word family, then by word: a checker sees a whole family, and parallel copies (the same word) side by side
src_=open(W2+'/tool/inventory.py').read(); ROOTS=eval(re.search(r'ROOTS=(\{.*?\})',src_,re.S).group(1))
fam3={}
for i in I3['items']: fam3[('ns:' if not i['leaf'] else 'decl:')+i['final']]=(i['roots'][0] if i['roots'] else (i['aword'] or i['stem'] or '')).lower()
for x in I3['fields']: fam3[f"field:{x['struct']}.{x['field']}"]=(x['roots'][0] if x['roots'] else (x['aword'] or '')).lower()
def tl(w): return [t.lower() for t in re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+",re.sub(r"[_'\d]+",' ',w))]
MERGE={'ridout':'roth','mordell':'lang','vojta':'lang','faltings':'lang','bombieri':'lang','zilber':'pink','riemann':'dedekind','submodulesystem':'submodulesystem'}
def family(d):
    f=fam3.get(d['key'])
    if f is None:
        r=sorted(set(tl(d['cur']))&ROOTS); f=r[0] if r else 'other'
    return MERGE.get(f,f)
for d in items: d['fam']=family(d)
items.sort(key=lambda d:(d['fam'],re.sub(r'_\d+$','',d['cur']).lower(),d['cur'].lower(),d['key']))
SIZE=int(sys.argv[1]) if len(sys.argv)>1 else 75; FIRST=int(sys.argv[2]) if len(sys.argv)>2 else 33
packets=[]; cur=[]
for n,d in enumerate(items):
    cur.append(d); nxt=items[n+1] if n+1<len(items) else None
    samew=nxt is not None and re.sub(r'_\d+$','',nxt['cur']).lower()==re.sub(r'_\d+$','',d['cur']).lower()
    if (len(cur)>=SIZE and not samew) or len(cur)>=SIZE*1.35: packets.append(cur); cur=[]
if cur:
    if packets and len(cur)<SIZE*0.4: packets[-1]+=cur
    else: packets.append(cur)
tot=0
for pi,pk in enumerate(packets,FIRST):
    pid=f'c-{pi:02d}'; keys=[d['key'] for d in pk]; tot+=len(keys)
    assert not os.path.exists(f'{W2}/out/{pid}.tsv'),pid
    txt=HEAD.replace('{OUT}',f'{W2}/out/{pid}.tsv').replace('{KEYS}',f'{W2}/packets/{pid}.keys').replace('{SCRATCH}',f'/tmp/claude-1000/s/134018066405/scratchpad/{pid}').replace('{TITLE}',f'packet {pid}').replace('{N}',str(len(keys)))+'\n'.join(item_md(d) for d in pk)+'\n'
    open(f'{W2}/packets/{pid}.md','w',encoding='utf-8').write(txt); open(f'{W2}/packets/{pid}.keys','w',encoding='utf-8').write('\n'.join(keys)+'\n')
for pi,pk in enumerate(packets,FIRST): print(f'c-{pi:02d}',len(pk),collections.Counter(d['fam'] for d in pk).most_common(4))
print('packets',len(packets),f'(c-{FIRST:02d}..c-{FIRST+len(packets)-1:02d}) items',tot,'| kept',sum(1 for d in items if d['new']==d['cur']),'renamed',sum(1 for d in items if d['new']!=d['cur']))
