"""Reading packets for the second inventory (data/inventory3.pkl): packets/h-NN.md from h-41 on, with keys in h-NN.keys
and the key table h-NN.keymap.tsv (key, release name). Items are listed file by file; sources are the tree of 17 Dec
(rename2/wt). Writes nothing else and removes nothing.   usage: packets3.py [items per packet] [first number]"""
import pickle, csv, collections, re, os, sys
R='/home/claude/alpoge-lean-readable'; W2='/home/claude/grh/levent/rename2'; W1='/home/claude/grh/levent/rename'; WT=W2+'/wt'
P3='/home/claude/grh/levent/pr3review/mine'
PM=dict(l.rstrip('\n').split('\t') for l in open(R+'/tools/projects.tsv',encoding='utf-8'))
I=pickle.load(open(W2+'/data/inventory3.pkl','rb')); items=I['items']; fields=I['fields']
inv=pickle.load(open(W2+'/data/inventory.pkl','rb')); words=inv['words']
loc=pickle.load(open(P3+'/loc.pkl','rb')); ent=pickle.load(open(P3+'/entities.pkl','rb'))
L2=pickle.load(open(W1+'/data/layout2.pkl','rb'))['path']; L3=pickle.load(open(W2+'/data/layout3.pkl','rb'))['path']
now={L2[o].replace('.','/'):L3[o].replace('.','/') for o in L3}
mp=pickle.load(open(W2+'/data/map-new.pkl.t10','rb')); dec=mp['dec']
ren={r['release_name']:r for r in csv.DictReader(open(WT+'/names/renames.tsv',encoding='utf-8',newline=''),delimiter='\t',quoting=csv.QUOTE_NONE)}
def absf(p,path):
    f=f"{WT}/projects/{PM[p]}/src/{now.get(path,path)}.lean"
    assert os.path.exists(f),f
    return f
kids=collections.defaultdict(list)
for o in loc:
    ps=o.split('.')
    for k in range(1,len(ps)): kids['.'.join(ps[:k])].append(o)
ROOTNOTE='a published result or notion'
# what each identified word was written for, and what became of it on 17 Dec
bycur=collections.defaultdict(list)
for b,d in dec.items(): bycur[d['cur'].lower()].append(d)
code_of={v['word']:c for c,v in words.items()}
def gloss(w):
    info=words.get(code_of.get(w,''),None); out=[f"- `{w}`"]
    ds=bycur.get(w.lower(),[])
    kept=[d for d in ds if d['new']==d['cur']]; rn=[d for d in ds if d['new']!=d['cur']]
    if info:
        dr=[ren[x] for x in info['renamed'] if x in ren]
        if dr: out.append('  - written for (given its own name in December): '+'; '.join(f"`{r['qualified_name']}`: {r['description'][:170]}" for r in dr[:2]))
    if kept: out.append(f"  - confirmed on 17 Dec for {len(kept)} declaration(s), e.g. `{kept[0]['final']}`: {kept[0]['why'][:200]}")
    if rn:
        c=collections.Counter(d['new'] for d in rn)
        out.append(f"  - replaced on 17 Dec on {len(rn)} declaration(s) it did not fit; the most frequent new names: "+', '.join(f"`{n}` ({k})" for n,k in c.most_common(4)))
    return '\n'.join(out)
def mention(i):
    ms=[]
    if i['roots']: ms.append(', '.join(i['roots'])+f" ({ROOTNOTE})")
    if i['aword']: ms.append(f"the identified word `{i['aword']}`")
    elif i.get('stem'): ms.append(f"the identified word `{i['stem']}`")
    return '; '.join(ms)
def item_md(i):
    key=('ns:' if not i['leaf'] else 'decl:')+i['final']; out=[]
    if i['leaf']:
        p,path,l0,l1,fin,kind=i['loc']
        out.append(f"- `{key}`  ({i['kind']}; in {len(i['projects'])} of 15 projects)\n  - source: `{absf(p,path)}` lines {l0}-{l1}")
    else:
        ms=kids.get(i['release'],[]); fc=collections.Counter(); p0=sorted(i['projects'])[0]
        for o in ms:
            if loc[o][0]==p0: fc[loc[o][1]]+=1
        direct=[o for o in ms if o.count('.')==i['release'].count('.')+1 and loc[o][0]==p0]
        direct.sort(key=lambda o:({'structure':0,'class':0,'inductive':0,'def':1,'abbrev':1}.get(loc[o][5],2),loc[o][1],loc[o][2]))
        out.append(f"- `{key}`  (namespace with {len(ms)} declarations; in {len(i['projects'])} of 15 projects)")
        out.append('  - main files: '+'; '.join(f"`{absf(p0,path)}` ({c})" for path,c in fc.most_common(3)))
        out.append('  - declarations directly inside (sample): '+'; '.join(f"{loc[o][5]} `{loc[o][4].split('.')[-1]}` ({loc[o][1].split('/')[-1]}:{loc[o][2]})" for o in direct[:10]))
        if i['kind']!='namespace': out.append(f"  - it is also a declaration ({i['kind']})")
    out.append(f"  - the name mentions: {mention(i)}"+(f"; the same machine-made word also sits on {i['others']} other declaration(s)" if i['others'] else ''))
    return key,'\n'.join(out),i['release']
def field_md(f):
    k=f"field:{f['struct']}.{f['field']}"; path=f['module'].replace('.','/'); p=f['projects'][0]; r=f['range']
    return k,(f"- `{k}`  (field of structure `{f['struct']}`; in {len(f['projects'])} of 15 projects)\n  - source: `{absf(p,path)}` lines {r[0]+1}-{r[2]+1}"
              f"\n  - the name mentions: {mention(f)}"),''
def where(i):
    if i.get('struct'): return (f['module'].replace('.','/') if False else i['module'].replace('.','/'),i['range'][0],0)
    if i['leaf']: return (i['loc'][1],i['loc'][2],0)
    return ('~',0,1)        # namespaces last
allit=[(where(i),'i',i) for i in items]+[(where(f),'f',f) for f in fields]
allit.sort(key=lambda x:(x[0][2],x[0][0],x[0][1]))
SIZE=int(sys.argv[1]) if len(sys.argv)>1 else 60; FIRST=int(sys.argv[2]) if len(sys.argv)>2 else 41
# cut at file boundaries where possible
packets=[]; cur=[]
for n,(w,t,x) in enumerate(allit):
    cur.append((t,x))
    nxt=allit[n+1][0][0] if n+1<len(allit) else None
    if len(cur)>=SIZE and nxt!=w[0] or len(cur)>=SIZE*1.3: packets.append(cur); cur=[]
if cur:
    if packets and len(cur)<SIZE*0.4: packets[-1]+=cur
    else: packets.append(cur)
BRIEF=open(W2+'/tool/brief3.md',encoding='utf-8').read(); tot=0; allkeys=set()
for pi,pk in enumerate(packets,FIRST):
    pid=f'h-{pi:02d}'; assert not os.path.exists(f'{W2}/out/{pid}.tsv'),pid
    mds=[]; keys=[]; aw=collections.Counter(); lastfile=None
    for t,x in pk:
        k,md,rel=(item_md(x) if t=='i' else field_md(x)); keys.append((k,rel))
        a=x.get('aword') or x.get('stem')
        if a: aw[a]+=1
        mds.append(md)
    out=f'{W2}/out/{pid}.tsv'; kf=f'{W2}/packets/{pid}.keys'; title=f'packet {pid}: {len(keys)} machine-made names'
    with open(f'{W2}/packets/{pid}.md','w',encoding='utf-8') as f:
        f.write(BRIEF.replace('{OUT}',out).replace('{KEYS}',kf).replace('{TITLE}',title).replace('{N}',str(len(keys))))
        if aw: f.write('\n\n## The identified words in this packet\n\n'+'\n'.join(gloss(w) for w,_ in aw.most_common())+'\n')
        f.write('\n\n## Items\n\nKeys are the names in the edition of 16 December; a namespace in a key may since have been renamed, so the\nfile shows the present spelling. Field keys are `field:<structure>.<field>`.\n\n'+'\n'.join(mds)+'\n')
    open(kf,'w',encoding='utf-8').write('\n'.join(k for k,r in keys)+'\n')
    with open(f'{W2}/packets/{pid}.keymap.tsv','w',encoding='utf-8') as f:
        for k,r in keys: f.write(f'{k}\t{r}\n')
    tot+=len(keys); allkeys|={k for k,r in keys}
print('packets',len(packets),f'(h-{FIRST:02d}..h-{FIRST+len(packets)-1:02d}) items',tot,'| distinct keys',len(allkeys),'| sizes',collections.Counter(len(p) for p in packets).most_common(6))
