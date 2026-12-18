"""What the third reading left unread: the declarations that still carry, as their own name, a word that the reading
replaced on another declaration; the lemma namespaces that did not move with a renamed definition (there must be
none); and the namespaces that are named with such a word without being a declaration. Counted on the names that the
maps of two regenerations give to every declaration of the index: the tree before the third reading and the tree
after it.   usage: remainder5.py <tag before> <tag after>"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from rename import Namer
import csv
W2 = '/home/claude/grh/levent/rename2'; P3 = '/home/claude/grh/levent/pr3review/mine'
TA, TB = sys.argv[1], sys.argv[2]
rel = pickle.load(open(W2 + '/data/relmap.pkl', 'rb')); loc = pickle.load(open(P3 + '/loc.pkl', 'rb'))
def names(tag):
    mp = pickle.load(open(f'{W2}/trees/{tag}/.map.pkl', 'rb')); N = Namer({k: v[0] for k, v in mp['pre'].items()}, {})
    return {o: N.rename(rel[o]) for o in loc if o in rel}
a = names(TA); b = names(TB); last = lambda q: q.rpartition('.')[2]
items = []
for f_ in ('items5', 'items5x', 'items5y', 'items5z', 'items5w'): items += pickle.load(open(f'{W2}/data/{f_}.pkl', 'rb'))
read = {i['release'] for i in items}
print('declarations of the index:', len(a), '| items of the third reading:', len(items))
print('declarations whose qualified name changes:', sum(1 for o in a if a[o] != b[o]), '| of them not items (a namespace above them, or a helper of an edit):', sum(1 for o in a if a[o] != b[o] and o not in read))
ren = collections.defaultdict(set)                    # a replaced word -> the names that took its place
for r in csv.DictReader(open(W2 + '/data/third-pass.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE):
    if r['decision'] == 'rename': ren[r['present_name']].add(r['new_name'])
carr = collections.defaultdict(list)
for o, q in b.items():
    if last(q) in ren: carr[last(q)].append(o)
unread = {w: [o for o in v if o not in read] for w, v in carr.items()}
print('words that the reading replaced on at least one declaration:', len(ren))
print('declarations that still carry such a word as their own name:', sum(map(len, carr.values())), '| read and kept:', sum(len(v) for v in carr.values()) - sum(map(len, unread.values())),
      '| never read:', sum(map(len, unread.values())), '| words on them:', sum(1 for v in unread.values() if v))
print('   most:', sorted(((len(v), w) for w, v in unread.items()), reverse=True)[:8])
# a renamed declaration that is also the namespace of others: they must have moved with it
moved = {a[o]: b[o] for o in a if a[o] != b[o] and last(a[o]) != last(b[o])}
follow = stuck = 0
for o in a:
    cs = a[o].split('.')
    for i in range(1, len(cs)):
        p = '.'.join(cs[:i])
        if p in moved:
            if b[o].startswith(moved[p] + '.'): follow += 1
            else: stuck += 1
print('declarations under a renamed declaration that moved with it:', follow, '| that did not:', stuck)
decl = set(b.values()); pure = collections.Counter()
for o, q in b.items():
    cs = q.split('.')
    for i in range(len(cs) - 1):
        p = '.'.join(cs[:i + 1])
        if cs[i] in ren and p not in decl: pure[p] += 1
print('namespaces named with a replaced word that are not a declaration:', len(pure), '| declarations under them:', sum(pure.values()))
if stuck: sys.exit(1)
