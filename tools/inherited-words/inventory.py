"""Inventory of the names to review (17 Dec 2026): declarations, structures and namespaces of the published tree that
still carry a dictionary word which (A) was written for one identified declaration, (B) is machine-made, names a
published result and sits on two or more of them, or (C) is machine-made and equals an A word up to the case of
its first letter. Writes rename2/data/inventory.pkl and prints counts."""
import pickle, csv, collections, re, io, subprocess, json, os
R='/home/claude/alpoge-lean-readable'; W2='/home/claude/grh/levent/rename2'; P3='/home/claude/grh/levent/pr3review/mine'
def tsvf(p): return list(csv.DictReader(open(p,encoding='utf-8',newline=''),delimiter='\t',quoting=csv.QUOTE_NONE))
def tsvg(ref,path):
    s=subprocess.run(['git','-C',R,'show',f'{ref}:{path}'],check=True,capture_output=True).stdout.decode('utf-8')
    return list(csv.DictReader(io.StringIO(s,newline=''),delimiter='\t',quoting=csv.QUOTE_NONE))
ident={r['original']:(r['readable'],r['evidence']) for r in tsvg('single-final','names/identifiers.tsv')}
ent=pickle.load(open(P3+'/entities.pkl','rb')); loc=pickle.load(open(P3+'/loc.pkl','rb'))
ren=tsvg('single-final','names/renames.tsv'); renrel={r['release_name']:r for r in ren}
prrows={r['release_name']:r for r in tsvg('refs/review/pr3','names/renames.tsv') if r['basis']=='Inherited word replaced'}
SPECIAL=('published equality','published target','reviewed definition','published theorem type')
ROOTS={'abc','artin','bogomolov','miyaoka','bombieri','lang','dedekind','faltings','mordell','ridout','roth','shafarevich','erdos','szemeredi','riemann','fueter','polya','silverman','serre','skolem','szpiro','vojta','zilber','pink','hooley','siegel','catalan','fermat','beal','buchi','goormaghtigh','tate','mazur','frey'}
def toks(w): return {t.lower() for t in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|\d+",w)}
def same(w,f): return f==w or f==w[:1].upper()+w[1:] or f==w[:1].lower()+w[1:]
bycode=collections.defaultdict(list)
for rel in ent: bycode[rel.split('.')[-1]].append(rel)
Awords={w.lower() for c,(w,ev) in ident.items() if ev in SPECIAL}
items=[]; words={}
for c,(w,ev) in ident.items():
    cs=bycode.get(c)
    if not cs: continue
    still=[x for x in cs if any(same(w,f) for f in ent[x]['final'])]
    if ev in SPECIAL: cls='A'
    elif ev=='signature' and w.lower() in Awords: cls='C'
    elif ev=='signature' and (toks(w)&ROOTS) and len(still)>=2: cls='B'
    else: continue
    if cls=='A' and len(cs)<2: continue                     # the word sits only on the declaration it was written for
    if not still: continue
    words[c]=dict(word=w,evidence=ev,cls=cls,carriers=len(cs),still=len(still),renamed=[x for x in cs if x not in still])
    for x in still:
        e=ent[x]; leaf=e['leaf']; l=loc.get(x)
        items.append(dict(code=c,word=w,cls=cls,evidence=ev,release=x,final=sorted(e['fq'])[0],finals=sorted(e['fq']),
                          kind=('/'.join(sorted(e['kinds'])) if leaf else 'namespace'),leaf=leaf,members=e['members'],
                          projects=sorted(e['proj']),loc=l,in_statements=bool(l and l[1].startswith('Statements/')),
                          pr=(prrows[x]['name'],prrows[x]['description'],prrows[x]['confidence']) if x in prrows else None))
print('words:',collections.Counter(v['cls'] for v in words.values()),' items:',collections.Counter(i['cls'] for i in items))
print('items in proof files (Statements/):',sum(i['in_statements'] for i in items))
todo=[i for i in items if not i['in_statements']]
print('to review:',len(todo),collections.Counter(i['cls'] for i in todo),'kinds',collections.Counter(i['kind'] for i in todo).most_common(8))
print('with a proposal from PR #3:',sum(1 for i in todo if i['pr']),'of',len(prrows))
miss=[r for r in prrows if r not in {i['release'] for i in todo}]
print('PR rows not in the inventory:',len(miss),miss[:5])
pickle.dump(dict(items=items,words=words),open(W2+'/data/inventory.pkl','wb'))
bw=collections.Counter(i['word'] for i in todo)
print('words to review:',len(bw),'; largest:',bw.most_common(12))
