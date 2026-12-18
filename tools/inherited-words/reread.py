"""Second reading (out/r-*.tsv) of the machine-made names kept on 17 Dec: the items the reader now renames go to
data/reread-changes.tsv (key, new_name, confidence, reason); they are checked with the new pass and enter the merge
through data/reconcile2.tsv.   usage: reread.py"""
import csv, glob, os, pickle, re, collections
W2='/home/claude/grh/levent/rename2'
I=pickle.load(open(W2+'/data/inventory3.pkl','rb')); rr={d['key']:d for d in I['reread']}
rows={}; bad=[]
for f in sorted(glob.glob(W2+'/out/r-[0-9][0-9].tsv')):
    pid=os.path.basename(f)[:-4]; keys=[l.strip() for l in open(f'{W2}/packets/{pid}.keys',encoding='utf-8') if l.strip()]
    got=list(csv.DictReader(open(f,encoding='utf-8',newline=''),delimiter='\t',quoting=csv.QUOTE_NONE))
    ks=[r['key'] for r in got]
    if sorted(ks)!=sorted(keys): bad.append((pid,'keys differ',len(set(keys)-set(ks)),len(set(ks)-set(keys))))
    for r in got:
        if r['key'] not in rr: bad.append((pid,'unknown key',r['key'])); continue
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*",r['new_name'] or ''): bad.append((pid,'not an identifier',r['key'],r['new_name'])); continue
        r['pid']=pid; rows[r['key']]=r
ch=[r for k,r in rows.items() if r['new_name']!=rr[k]['cur']]
print('second reading:',len(rows),'of',len(rr),'| kept again',len(rows)-len(ch),'| now renamed',len(ch),'| problems',bad)
print('by former word:',collections.Counter(re.sub(r'_\d+$','',rr[r['key']]['cur']) for r in ch).most_common(14))
with open(W2+'/data/reread-changes.tsv','w',encoding='utf-8',newline='') as f:
    f.write('key\tnew_name\tconfidence\treason\tpacket\n')
    for r in sorted(ch,key=lambda r:r['key']): f.write('\t'.join([r['key'],r['new_name'],r['confidence'],re.sub(r'\s+',' ',r['reason']),r['pid']])+'\n')
