"""Compare a regenerated tree with the published one (rename/trees/final): same files up to the module renames of this
pass, same number of lines, and every changed line differs only in identifier words (and, in import lines, module names).
usage: shape.py <tag>"""
import sys, os, re, pickle, collections
sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
W2 = '/home/claude/grh/levent/rename2'; TAG = sys.argv[1]
mp = pickle.load(open(W2 + '/data/map-new.pkl', 'rb')); F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
COMP = re.compile(r"[^\W\d][\w'!?]*")
tot = collections.Counter(); bad = []
for pr in PD:
    new = f'{W2}/trees/{TAG}/{pr}'; old = f'{WORK}/trees/final/{pr}'
    mo, mn = F['modmap'].get(pr, {}), mp['modmap'].get(pr, {})
    pairs = {}
    for b in set(mo) | set(mn):
        pairs[mo.get(b, b).replace('.', '/') + '.lean'] = mn.get(b, mo.get(b, b)).replace('.', '/') + '.lean'
    seen = set()
    for root, ds, fs in os.walk(old):
        for f in fs:
            if not f.endswith('.lean'): continue
            ro = os.path.relpath(os.path.join(root, f), old); rn = pairs.get(ro, ro); seen.add(rn)
            pn = os.path.join(new, rn)
            if not os.path.exists(pn): bad.append((pr, ro, 'missing in the new tree as ' + rn)); continue
            a = open(os.path.join(old, ro), encoding='utf-8').read(); b = open(pn, encoding='utf-8').read()
            tot['files'] += 1
            if rn != ro: tot['files renamed'] += 1
            if a == b: continue
            tot['files changed'] += 1
            la = a.split('\n'); lb = b.split('\n')
            if len(la) != len(lb): bad.append((pr, ro, f'line count {len(la)} -> {len(lb)}')); continue
            for i, (x, y) in enumerate(zip(la, lb)):
                if x == y: continue
                tot['lines changed'] += 1
                if COMP.split(x) != COMP.split(y):
                    sx = COMP.sub('', x).replace(' ', ''); sy = COMP.sub('', y).replace(' ', '')
                    if sx == sy and len(x) - len(x.lstrip()) != len(y) - len(y.lstrip()): tot['lines re-indented'] += 1
                    elif sx.replace('.', '') == sy.replace('.', ''): tot['lines with a qualification added or removed'] += 1
                    else: bad.append((pr, ro, i + 1, x[:120], y[:120]))
    extra = 0
    for root, ds, fs in os.walk(new):
        for f in fs:
            if f.endswith('.lean') and os.path.relpath(os.path.join(root, f), new) not in seen: extra += 1
    if extra: bad.append((pr, 'extra files', extra))
print(dict(tot)); print('problems:', len(bad))
for x in bad[:25]: print('  ', x)
