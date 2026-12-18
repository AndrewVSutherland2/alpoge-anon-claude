"""Reading packets for the names of the inventory (rename2/data/inventory.pkl, fields.pkl): rename2/packets/h-NN.md
with keys in h-NN.keys and the hidden key table h-NN.keymap.tsv (key, release name)."""
import pickle, csv, collections, re, os, subprocess, io, glob, sys
R='/home/claude/alpoge-lean-readable'; W2='/home/claude/grh/levent/rename2'; W1='/home/claude/grh/levent/rename'
P3='/home/claude/grh/levent/pr3review/mine'
PM=dict(l.rstrip('\n').split('\t') for l in open(R+'/tools/projects.tsv',encoding='utf-8'))
inv=pickle.load(open(W2+'/data/inventory.pkl','rb')); items=[i for i in inv['items'] if not i['in_statements']]; words=inv['words']
F=pickle.load(open(W2+'/data/fields.pkl','rb')); loc=pickle.load(open(P3+'/loc.pkl','rb')); ent=pickle.load(open(P3+'/entities.pkl','rb'))
ren={r['release_name']:r for r in csv.DictReader(open(R+'/names/renames.tsv',encoding='utf-8',newline=''),delimiter='\t',quoting=csv.QUOTE_NONE)}
# December: names a reader returned unchanged (keyed by the name before the final renaming -> release name)
kept={}
try:
    MA=pickle.load(open(W1+'/data/map-all.pkl','rb')); M=pickle.load(open(W1+'/data/master.pkl','rb'))
    for b,why in MA.get('kept',{}).items():
        if b in M: kept[M[b]['orig']]=why
except Exception as e: print('no December kept list:',e)
def absf(p,path): return f"{R}/projects/{PM[p]}/src/{path}.lean"
def rep(l):   # representative location: prefer project-11, then the first
    return l
# members of namespaces: release prefix -> leaf release names
kids=collections.defaultdict(list)
for o in loc:
    ps=o.split('.')
    for k in range(1,len(ps)): kids['.'.join(ps[:k])].append(o)
# published statements: where a word is declared
stm={}
for f in sorted(glob.glob(R+'/statements/*.lean')):
    for n,l in enumerate(open(f,encoding='utf-8'),1):
        m=re.match(r"\s*(?:noncomputable\s+)?(?:def|abbrev|structure|class|inductive|theorem)\s+([\w.']+)",l)
        if m: stm.setdefault(m.group(1).split('.')[-1],[]).append((os.path.basename(f),n))
EVNOTE={'reviewed definition':'a reviewer chose this word for one definition',
        'published equality':'taken from the published statements, with `Impl` appended, for the internal counterpart of one published definition',
        'published target':'the word of the theorem that a proof file proves','published theorem type':'taken from the type of one theorem of the published statements',
        'signature':'machine-made from the signature of one declaration'}
byword=collections.defaultdict(list)
for i in items: byword[(i['cls'],i['word'],i['code'])].append(i)
fbyword=collections.defaultdict(list)
for (s,f,projs,m,r) in F['hits']: fbyword[f].append((s,f,projs,m,r))
def item_md(i):
    key=('ns:' if not i['leaf'] else 'decl:')+i['final']; out=[]
    if i['leaf']:
        p,path,l0,l1,fin,kind=i['loc']
        out.append(f"- `{key}`  ({i['kind']}; in {len(i['projects'])} of 15 projects)\n  - source: `{absf(p,path)}` lines {l0}-{l1}")
    else:
        ms=kids.get(i['release'],[]); fc=collections.Counter()
        p0=sorted(i['projects'])[0]
        for o in ms:
            if loc[o][0]==p0: fc[loc[o][1]]+=1
        direct=[o for o in ms if o.count('.')==i['release'].count('.')+1 and loc[o][0]==p0]
        direct.sort(key=lambda o:({'structure':0,'class':0,'inductive':0,'def':1,'abbrev':1}.get(loc[o][5],2),loc[o][1],loc[o][2]))
        out.append(f"- `{key}`  (namespace with {len(ms)} declarations; in {len(i['projects'])} of 15 projects)")
        out.append('  - main files: '+'; '.join(f"`{absf(p0,path)}` ({c})" for path,c in fc.most_common(3)))
        out.append('  - declarations directly inside (sample): '+'; '.join(f"{loc[o][5]} `{loc[o][4].split('.')[-1]}` ({loc[o][1].split('/')[-1]}:{loc[o][2]})" for o in direct[:10]))
        if i['kind']!='namespace': out.append(f"  - it is also a declaration ({i['kind']})")
    if i['pr']: out.append(f"  - outside proposal: `{i['pr'][0]}` ({i['pr'][2] or 'no confidence given'}): {i['pr'][1]}")
    if i['release'] in kept: out.append(f"  - a reader kept this name in December: {kept[i['release']]}")
    return key,'\n'.join(out),i['release']
def word_md(cls,w,code):
    its=sorted(byword[(cls,w,code)],key=lambda i:(i['loc'][1] if i['loc'] else '',i['final']))
    info=words[code]; md=[]; keys=[]
    note=EVNOTE[info['evidence']]
    head=f"### Word `{w}`: {note}. {info['carriers']} declarations or namespaces had it; {info['still']} still do."
    md.append(head)
    rn=[ren[x] for x in info['renamed'] if x in ren]
    if rn: md.append('Given their own names in December (one of these is probably the declaration the word was written for): '+'; '.join(f"`{r['qualified_name']}` ({r['basis']}: {r['description'][:140]})" for r in rn[:4]))
    if info['evidence']=='published equality':
        pw=w[:-4] if w.endswith('Impl') else w; hits=stm.get(pw,[])+stm.get(pw[:1].upper()+pw[1:],[])+stm.get(pw[:1].lower()+pw[1:],[])
        if hits: md.append(f"The published statements declare `{pw}` in: "+', '.join(f"statements/{f}:{n}" for f,n in sorted(set(hits))[:5]))
    insta=[i for i in inv['items'] if i['code']==code and i['in_statements']]
    if insta: md.append(f"Also carried, rightly, by {len(insta)} theorems of the proof files (`Statements/…Proved*.lean`), which are not items.")
    md.append('')
    for i in its:
        k,t,rel=item_md(i); md.append(t); keys.append((k,rel))
    fl=fbyword.get(w,[])+([] if w[:1].lower()+w[1:]==w else [])
    if fl:
        md.append('\nStructure fields with this word (key `field:<structure>.<field>`):')
        for (s,f,projs,m,r) in sorted(fl):
            path=m.replace('.','/'); p=projs[0]
            ln=f" lines {r[0]+1}-{r[2]+1}" if r else ''
            k=f'field:{s}.{f}'; md.append(f"- `{k}`  (field of structure `{s}`; in {len(projs)} of 15 projects)\n  - source: `{absf(p,path)}`{ln}")
            keys.append((k,''))
    return '\n'.join(md)+'\n',keys
order=sorted(byword,key=lambda k:({'A':0,'C':0,'B':1}[k[0]],words[k[2]]['evidence'],k[1].lower()))
# fields whose word has no declaration item: attach to a pseudo group
have={k[1] for k in byword}
orphan=sorted({f for f in fbyword if f not in have})
SIZE=int(sys.argv[1]) if len(sys.argv)>1 else 60
packets=[]; cur=[]; n=0
for k in order:
    md,keys=word_md(*k)
    if cur and n+len(keys)>SIZE*1.25: packets.append(cur); cur=[]; n=0
    cur.append((md,keys)); n+=len(keys)
    if n>=SIZE: packets.append(cur); cur=[]; n=0
if orphan:
    md=['### Structure fields whose word no listed declaration carries (key `field:<structure>.<field>`)']; keys=[]
    for f in orphan:
        for (s,ff,projs,m,r) in sorted(fbyword[f]):
            ln=f" lines {r[0]+1}-{r[2]+1}" if r else ''; k=f'field:{s}.{ff}'
            md.append(f"- `{k}`  (field of structure `{s}`; in {len(projs)} of 15 projects)\n  - source: `{absf(projs[0],m.replace('.','/'))}`{ln}"); keys.append((k,''))
    cur.append(('\n'.join(md)+'\n',keys)); n+=len(keys)
if cur: packets.append(cur)
BRIEF=open(W2+'/tool/brief2.md',encoding='utf-8').read()
for f in glob.glob(W2+'/packets/h-*'): os.remove(f)
tot=0
for pi,pk in enumerate(packets,1):
    pid=f'h-{pi:02d}'; keys=[k for md,ks in pk for k in ks]; tot+=len(keys)
    out=f'{W2}/out/{pid}.tsv'; kf=f'{W2}/packets/{pid}.keys'
    title=f'packet {pid}: {len(pk)} words'
    with open(f'{W2}/packets/{pid}.md','w',encoding='utf-8') as f:
        f.write(BRIEF.replace('{OUT}',out).replace('{KEYS}',kf).replace('{TITLE}',title).replace('{N}',str(len(keys))))
        f.write('\n\n## Items\n\n'+'\n'.join(md for md,ks in pk))
    open(kf,'w',encoding='utf-8').write('\n'.join(k for k,r in keys)+'\n')
    with open(f'{W2}/packets/{pid}.keymap.tsv','w',encoding='utf-8') as f:
        for k,r in keys: f.write(f'{k}\t{r}\n')
    print(pid,len(keys),'items;',len(pk),'words:',', '.join(re.search(r'Word `([^`]+)`',md).group(1) if 'Word `' in md else 'fields' for md,ks in pk[:6]),'...' if len(pk)>6 else '')
print('packets',len(packets),'items',tot,'| distinct keys',len({k for pk in packets for md,ks in pk for k,r in ks}))
