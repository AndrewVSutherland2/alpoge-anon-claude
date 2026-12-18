"""release qualified prefix -> qualified prefix in the tree before the final renaming (the keys of the name map)"""
import pickle, collections
W1='/home/claude/grh/levent/rename'
def build():
    M=pickle.load(open(W1+'/data/master.pkl','rb')); rel=collections.defaultdict(set)
    for b,d in M.items():
        bs=b.split('.'); os_=d['orig'].split('.')
        if len(bs)!=len(os_): continue
        for k in range(1,len(bs)+1): rel['.'.join(os_[:k])].add('.'.join(bs[:k]))
    amb={k:v for k,v in rel.items() if len(v)>1}
    return {k:next(iter(v)) for k,v in rel.items() if len(v)==1}, amb, M
if __name__=='__main__':
    r,amb,M=build(); print('release prefixes',len(r),'ambiguous',len(amb)); print(list(amb.items())[:5])
    pickle.dump(r,open('/home/claude/grh/levent/rename2/data/relmap.pkl','wb'))
