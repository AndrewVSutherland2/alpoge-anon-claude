"""Declarations whose machine-made word is built on an affected word (`relativeInequalityAt_8`, `szpiroCountIdentity`):
for each, the carriers of that word among its dependencies. Writes data/derived.pkl."""
import json,gzip,os,csv,collections,pickle,re
R='/home/claude/alpoge-lean-readable'; V=R+'/explorer/data/views'; W2='/home/claude/grh/levent/rename2'
inv=pickle.load(open(W2+'/data/inventory.pkl','rb'))
aff={v['word']:c for c,v in inv['words'].items()}           # word -> code
ident={r['original']:(r['readable'],r['evidence']) for r in csv.DictReader(open(R+'/names/identifiers.tsv',encoding='utf-8',newline=''),delimiter='\t',quoting=csv.QUOTE_NONE)}
def norm(w): return w.replace('_','').lower()
stems={norm(w):w for w in aff if len(norm(w))>=9}
# dictionary words that contain a stem and are not affected words themselves
allwords={w:(c,ev) for c,(w,ev) in ident.items()}
def stem_of(w):
    n=norm(re.sub(r'_\d+$','',w)); hits=[s for s in stems if s in n and n!=s]
    return max(hits,key=len) if hits else None
comp={w:stem_of(w) for w in allwords if w not in aff}
comp={w:s for w,s in comp.items() if s}
print('compound dictionary words:',len(comp))
def clean(n):
    if n.startswith('_private.'):
        k=n.find('.0.'); return n[k+3:] if k>=0 else n
    return n
D={}     # release name of the compound declaration -> dict
for v in sorted(os.listdir(V)):
    g=f'{V}/{v}/graph.json.gz'
    if not os.path.exists(g): continue
    d=json.load(gzip.open(g,'rt',encoding='utf-8')); priv=d.get('priv',{})
    names=[clean(priv.get(str(i),n)) for i,n in enumerate(d['name'])]; origs=[clean(o) for o in d['orig']]
    for i,n in enumerate(names):
        w=n.rsplit('.',1)[-1]
        if w not in comp: continue
        o=origs[i]
        if o in D: continue
        stemw=stems[comp[w]]; code=aff[stemw]
        deps=d['deps'][i][0::2]
        car=sorted({origs[j] for j in deps if code in origs[j].split('.')})
        # carriers of the same word under another case (separate code)
        D[o]=dict(final=n,word=w,stem=stemw,kind=d['kinds'][d['kind'][i]],carriers=car,project=d['project'],
                  file=d['files'][d['file'][i]]['path'] if d['file'][i] is not None and d['file'][i]>=0 else '',l0=d['l0'][i])
print('declarations with a compound word:',len(D))
c=collections.Counter(('with carrier deps' if x['carriers'] else 'no carrier among deps') for x in D.values()); print(c)
bs=collections.Counter(x['stem'] for x in D.values()); print(bs.most_common(25))
pickle.dump(D,open(W2+'/data/derived.pkl','wb'))
