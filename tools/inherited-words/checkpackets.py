"""Packets for a second, independent check of every decision of the naming review (rename2/data/map-new.pkl: dec):
rename2/packets/c-NN.md with keys in c-NN.keys; output rename2/out/c-NN.tsv."""
import pickle, csv, collections, re, os, glob, sys
R='/home/claude/alpoge-lean-readable'; W2='/home/claude/grh/levent/rename2'; P3='/home/claude/grh/levent/pr3review/mine'
PM=dict(l.rstrip('\n').split('\t') for l in open(R+'/tools/projects.tsv',encoding='utf-8'))
inv=pickle.load(open(W2+'/data/inventory.pkl','rb')); F=pickle.load(open(W2+'/data/fields.pkl','rb'))
loc=pickle.load(open(P3+'/loc.pkl','rb')); mp=pickle.load(open(W2+'/data/map-new.pkl','rb')); dec=mp['dec']
bykey={d['key']:d for d in dec.values()}
def absf(p,path): return f"{R}/projects/{PM[p]}/src/{path}.lean"
kids=collections.defaultdict(list)
for o,l in loc.items():
    ps=o.split('.')
    for k in range(1,len(ps)): kids['.'.join(ps[:k])].append(o)
where={}; kindof={}; nproj={}
for i in inv['items']:
    key=('ns:' if not i['leaf'] else 'decl:')+i['final']
    if i['leaf']:
        p,path,l0,l1,fin,kind=i['loc']; where[key]=f"`{absf(p,path)}` lines {l0}-{l1}"
    else:
        fc=collections.Counter((loc[o][0],loc[o][1]) for o in kids.get(i['release'],[]))
        where[key]='namespace; main files: '+'; '.join(f"`{absf(p,path)}` ({c})" for (p,path),c in fc.most_common(3))
    kindof[key]=i['kind']; nproj[key]=len(i['projects'])
for (s,f,projs,m,r) in F['hits']:
    key=f'field:{s}.{f}'; ln=f" lines {r[0]+1}-{r[2]+1}" if r else ''
    where[key]=f"`{absf(projs[0],m.replace('.','/'))}`{ln} (the structure)"; kindof[key]='field'; nproj[key]=len(projs)
HEAD = '''# Second check of a naming review: {TITLE}

A readable edition of a large Lean 4 development (formal proofs in Diophantine geometry and analytic number theory by
L. Alpöge and collaborators) is published. The authors released the source with every identifier word replaced by a
code; a code stands for a *spelling*, and the readable edition replaced each code by ONE word everywhere. Some of those
words were written for one particular declaration, and every other declaration with the same code carries the word
too, whether or not it fits: `abc_and_logarithmicRadicalBound` was the abc theorem in one place and a ring of integers
`{a | w a ≤ 1}` in ten others. A first reader went through every declaration, namespace and structure field that
carries such a word and decided, item by item, either to **keep** the word (it is true of the item) or to **rename**
the item from what its Lean code says, and wrote a one-line description.

**Your job is to check each of these {N} decisions independently against the Lean source**: the decision, the name and
the description. The names will be published and cited; a first check of an earlier batch found many descriptions
wrong or imprecise (a hypothesis left out, "exactly" where the source has "at most", a stronger or weaker statement
than the Lean one). Assume nothing until you have read the code.

## What to check for each item

1. **The decision.** A kept word must be true of the item: it is the declaration the word was written for, a parallel
   copy of it in another setting, or an accurate description (the author did reuse honest generic words such as
   "count", "height", "Siegel", "tangent"). A suffix `Impl` on a word from the published statements only marks an
   internal counterpart and is no reason to rename. A machine-made word (`abcStatementLeLog`, `arithmeticRoth_15`) is
   true of an item when the published names inside it really are what the item is about, however bland it is. An item
   whose word says something false of it should have been renamed.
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

## How to read the source

- Read-only tree: `/home/claude/alpoge-lean-readable/projects/<project>/src/...`. Each item gives an absolute path and
  lines (for a field: of its structure; for a namespace: its main files). The tree still shows the OLD names: the
  decisions are not applied yet. Read the item and as much of what it uses as you need (`sed -n 'A,Bp' file`, `grep`);
  do not print whole large files.
- Authentic words: anything from Mathlib; **plain words** the release never coded (test with
  `python3 /home/claude/grh/levent/rename/tool/isplain.py word1 word2`); the 2,193 names chosen in December,
  `/home/claude/alpoge-lean-readable/names/renames.tsv` (grep it, do not read it whole); and the published statements
  `/home/claude/alpoge-lean-readable/statements/*.lean`. Every other coded word may be wrong in the same way: do not
  rely on the names of the declarations you meet while reading.
- The same declaration can exist in several projects; where an item is in more than one, the copies are normally
  identical. Say so in `note` if you find they are not.
- Do not modify anything under `/home/claude/alpoge-lean-readable`, do not run `git`, `lake` or `lean`, never delete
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
items=[d for d in dec.values() if d.get('pid','').startswith('h-') or d.get('pid')=='reconciled']
byword=collections.defaultdict(list)
for d in items: byword[d['cur']].append(d)
SIZE=int(sys.argv[1]) if len(sys.argv)>1 else 75
order=sorted(byword,key=lambda w:(min(d['key'] for d in byword[w]).split(':',1)[1].split('.')[0].lower(),w.lower()))
order=sorted(byword,key=lambda w:w.lower())
packets=[]; cur=[]; n=0
for w in order:
    ds=sorted(byword[w],key=lambda d:d['key'])
    if cur and n+len(ds)>SIZE*1.2: packets.append(cur); cur=[]; n=0
    cur.append((w,ds)); n+=len(ds)
    if n>=SIZE: packets.append(cur); cur=[]; n=0
if cur: packets.append(cur)
for f in glob.glob(W2+'/packets/c-*'): os.remove(f)
tot=0
for pi,pk in enumerate(packets,1):
    pid=f'c-{pi:02d}'; keys=[d['key'] for w,ds in pk for d in ds]; tot+=len(keys)
    md=[]
    for w,ds in pk:
        md.append(f"\n### Word `{w}` ({len(ds)} items: {sum(1 for d in ds if d['new']==d['cur'])} kept, {sum(1 for d in ds if d['new']!=d['cur'])} renamed)")
        md+= [item_md(d) for d in ds]
    txt=HEAD.replace('{OUT}',f'{W2}/out/{pid}.tsv').replace('{KEYS}',f'{W2}/packets/{pid}.keys').replace('{SCRATCH}',f'/tmp/claude-1000/s/134018066405/scratchpad/{pid}').replace('{TITLE}',f'packet {pid}').replace('{N}',str(len(keys)))+'\n'.join(md)+'\n'
    open(f'{W2}/packets/{pid}.md','w',encoding='utf-8').write(txt); open(f'{W2}/packets/{pid}.keys','w',encoding='utf-8').write('\n'.join(keys)+'\n')
    print(pid,len(keys),'items',len(pk),'words')
print('packets',len(packets),'items',tot)
