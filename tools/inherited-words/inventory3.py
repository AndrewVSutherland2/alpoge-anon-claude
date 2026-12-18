"""Second inventory (18 Dec 2026): machine-made names that MENTION a published result or one of the identified words
and that no reader has read. An entity (declaration, structure or namespace of the tree of 16 Dec) is an item when
 - its last word is a dictionary word that is not one of the 480 identified words and was not in the first inventory,
 - it still carries that word (it was not named individually in December and not renamed by rule on 17 Dec), and
 - the word (a) has a token naming a published result (ROOTS of inventory.py), or (b) contains one of the 480
   identified words as a run of its camel-case tokens (the whole word when the identified word has one token), or
   (c) was listed as built on a replaced word (data/derived.pkl) and did not follow.
Structure fields with such a word are items too. Also lists, for a second reading under the same rule, the machine-made
names of the first inventory (class B) that were kept on 17 Dec.
Writes data/inventory3.pkl {'items', 'fields', 'reread'}."""
import pickle, csv, collections, re, io, subprocess, os
R='/home/claude/alpoge-lean-readable'; W2='/home/claude/grh/levent/rename2'; P3='/home/claude/grh/levent/pr3review/mine'
def tsvg(ref,path):
    s=subprocess.run(['git','-C',R,'show',f'{ref}:{path}'],check=True,capture_output=True).stdout.decode('utf-8')
    return list(csv.DictReader(io.StringIO(s,newline=''),delimiter='\t',quoting=csv.QUOTE_NONE))
ident={r['original']:(r['readable'],r['evidence']) for r in tsvg('single-final','names/identifiers.tsv')}
ev_of={w:ev for w,ev in ident.values()}
ent=pickle.load(open(P3+'/entities.pkl','rb')); loc=pickle.load(open(P3+'/loc.pkl','rb'))
inv=pickle.load(open(W2+'/data/inventory.pkl','rb')); INV=inv['words']
D=pickle.load(open(W2+'/data/derived.pkl','rb'))
followed={r['release_name'] for r in csv.DictReader(open(W2+'/data/derived-names.tsv',encoding='utf-8'),delimiter='\t')}
mp=pickle.load(open(W2+'/data/map-new.pkl.t10','rb')); dec=mp['dec']
src=open(W2+'/tool/inventory.py').read(); ROOTS=eval(re.search(r'ROOTS=(\{.*?\})',src,re.S).group(1))
SPECIAL=('published equality','published target','reviewed definition','published theorem type')
def tl(w): return [t.lower() for t in re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+",re.sub(r"[_'\d]+",' ',w))]
def same(w,f): return f==w or f==w[:1].upper()+w[1:] or f==w[:1].lower()+w[1:]
Abase={}
for c,(w,ev) in ident.items():
    if ev in SPECIAL:
        t=tuple(tl(w))
        if t: Abase.setdefault(t,w)
maxlen=max(map(len,Abase))
def hasA(w):
    t=tl(w)
    for i in range(len(t)):
        for n in range(1,min(maxlen,len(t)-i)+1):
            k=tuple(t[i:i+n])
            if k in Abase and (n>=2 or len(t)==1): return Abase[k]
    return None
def mention(w):
    """what the word mentions: (roots, identified word) or None"""
    root=sorted(set(tl(w))&ROOTS); a=hasA(w)
    return (root,a) if (root or a) else None
bycode=collections.defaultdict(list)
for rel in ent: bycode[rel.split('.')[-1]].append(rel)
items=[]; cnt=collections.Counter()
for x,e in sorted(ent.items()):
    c=x.split('.')[-1]
    if c not in ident: continue
    w,ev=ident[c]
    if ev in SPECIAL or c in INV: continue
    if not any(same(w,f) for f in e['final']): continue
    if x in followed: continue
    m=mention(w); d=x in D
    if not (m or d): continue
    l=loc.get(x); leaf=e['leaf']
    if l and l[1].startswith('Statements/'): cnt['in a proof file (Statements/): not an item']+=1; continue
    others=[y for y in bycode[c] if y!=x and any(same(w,f) for f in ent[y]['final'])]
    items.append(dict(code=c,word=w,cls='D',evidence=ev,release=x,final=sorted(e['fq'])[0],finals=sorted(e['fq']),
                      kind=('/'.join(sorted(e['kinds'])) if leaf else 'namespace'),leaf=leaf,members=e['members'],projects=sorted(e['proj']),loc=l,
                      roots=(m[0] if m else []),aword=(m[1] if m else None),stem=(D[x]['stem'] if d else None),others=len(others)))
    cnt['item: '+('declaration' if leaf else 'namespace')]+=1
# structure fields
F=pickle.load(open(W2+'/data/fields.pkl','rb')); done={(s,f) for (s,f,_,_,_) in F['hits']}
fields=[]
for s,v in sorted(F['structs'].items()):
    for f in v['fields']:
        if (s,f) in done or f not in ev_of or ev_of[f] in SPECIAL: continue
        m=mention(f)
        if not m: continue
        fields.append(dict(struct=s,field=f,projects=sorted(v['proj']),module=v['m'],range=v['r'],roots=m[0],aword=m[1],evidence=ev_of[f]))
cnt['item: structure field']=len(fields)
# second reading: machine-made names (class B) that the first reading kept
w2cls={v['word']:v['cls'] for v in INV.values()}
reread=[dict(base=b,**d) for b,d in sorted(dec.items()) if d['new']==d['cur'] and w2cls.get(d['cur'])=='B']
cnt['second reading: machine-made names kept on 17 Dec']=len(reread)
for k,n in sorted(cnt.items()): print(f'{n:6d}  {k}')
print('distinct words:',len({i['word'] for i in items}),'| fields in',len({f['struct'] for f in fields}),'structures | reread kinds',collections.Counter(r['kind'] for r in reread))
pickle.dump(dict(items=items,fields=fields,reread=reread),open(W2+'/data/inventory3.pkl','wb'))
