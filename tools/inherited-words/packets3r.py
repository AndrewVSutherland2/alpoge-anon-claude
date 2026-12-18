"""Second reading, under the rule of 18 Dec, of the machine-made names (class B) that the reading of 17 Dec kept:
packets/r-NN.md with keys in r-NN.keys. Results go to out/r-NN.tsv (key, new_name, confidence, reason).
usage: packets3r.py [items per packet]"""
import pickle, csv, collections, re, os, sys
R='/home/claude/alpoge-lean-readable'; W2='/home/claude/grh/levent/rename2'; W1='/home/claude/grh/levent/rename'; WT=W2+'/wt'
P3='/home/claude/grh/levent/pr3review/mine'
PM=dict(l.rstrip('\n').split('\t') for l in open(R+'/tools/projects.tsv',encoding='utf-8'))
I=pickle.load(open(W2+'/data/inventory3.pkl','rb')); rr=I['reread']
loc=pickle.load(open(P3+'/loc.pkl','rb')); F=pickle.load(open(W2+'/data/fields.pkl','rb'))
L2=pickle.load(open(W1+'/data/layout2.pkl','rb'))['path']; L3=pickle.load(open(W2+'/data/layout3.pkl','rb'))['path']
now={L2[o].replace('.','/'):L3[o].replace('.','/') for o in L3}
def absf(p,path):
    f=f"{WT}/projects/{PM[p]}/src/{now.get(path,path)}.lean"; assert os.path.exists(f),f; return f
kids=collections.defaultdict(list)
for o in loc:
    ps=o.split('.')
    for k in range(1,len(ps)): kids['.'.join(ps[:k])].append(o)
fh={(s,f):(projs,m,r) for (s,f,projs,m,r) in F['hits']}
its=[]
for d in rr:
    k=d['key']; kind,_,name=k.partition(':'); out=[]
    if kind=='decl':
        l=loc[d['release']]; p,path,l0,l1,fin,kd=l
        out.append(f"- `{k}`  ({kd})\n  - source: `{absf(p,path)}` lines {l0}-{l1}"); w=(path,l0)
    elif kind=='field':
        s,_,f=name.rpartition('.'); projs,m,r=fh[(s,f)]
        out.append(f"- `{k}`  (field of structure `{s}`)\n  - source: `{absf(projs[0],m.replace('.','/'))}` lines {r[0]+1}-{r[2]+1}"); w=(m.replace('.','/'),r[0])
    else:
        ms=kids.get(d['release'],[]); fc=collections.Counter(); p0=sorted({loc[o][0] for o in ms})[0]
        for o in ms:
            if loc[o][0]==p0: fc[loc[o][1]]+=1
        out.append(f"- `{k}`  (namespace with {len(ms)} declarations)\n  - main files: "+'; '.join(f"`{absf(p0,path)}` ({c})" for path,c in fc.most_common(3))); w=('~',0)
    out.append(f"  - description given on 17 Dec: {d['why'][:420]}")
    if d.get('why1') and d['why1']!=d['why']: out.append(f"  - the first reader's reason for keeping: {d['why1'][-300:]}")
    its.append((w,k,'\n'.join(out)))
its.sort()
SIZE=int(sys.argv[1]) if len(sys.argv)>1 else 57
BRIEF=open(W2+'/tool/brief3.md',encoding='utf-8').read()
EXTRA="""

## These items were read once before

Every item of this packet was read on 17 December and its name was KEPT. The rule then was looser: a machine-made
name was also kept when it only named the namespace or the development the item belongs to. Each item shows the
description written then and, where there is one, the reason given for keeping. Decide each item afresh under the
rule above: keep the name (return it unchanged) when what it mentions is what the item is about; otherwise rename
it. The earlier description is usually accurate and can be reused or corrected as the `reason`.
"""
npk=-(-len(its)//SIZE); per=-(-len(its)//npk)
for k in range(npk):
    pk=its[k*per:(k+1)*per]; pid=f'r-{k+1:02d}'; out=f'{W2}/out/{pid}.tsv'; kf=f'{W2}/packets/{pid}.keys'
    assert not os.path.exists(out)
    b=BRIEF.replace('{OUT}',out).replace('{KEYS}',kf).replace('{TITLE}',f'packet {pid}: {len(pk)} names kept on 17 December, read again').replace('{N}',str(len(pk)))
    b=b.replace('Each item says what its name mentions. For an identified word, the section "The identified words in this packet"\nsays what the word was written for and what it is called in the tree now.\n','')
    open(f'{W2}/packets/{pid}.md','w',encoding='utf-8').write(b+EXTRA+'\n\n## Items\n\nKeys are the names in the edition of 16 December; a namespace in a key may since have been renamed, so the\nfile shows the present spelling.\n\n'+'\n'.join(x[2] for x in pk)+'\n')
    open(kf,'w',encoding='utf-8').write('\n'.join(x[1] for x in pk)+'\n')
    print(pid,len(pk),os.path.getsize(f'{W2}/packets/{pid}.md'))
