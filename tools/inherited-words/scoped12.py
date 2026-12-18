"""Project-12 word overrides (names/scoped.tsv): (a) data/scoped-follow.tsv, shared declarations that carry a project-12
word in project 12 and another word elsewhere (they follow the other projects); (b) packet h-39 for the names that
exist only in project 12 (or, for one namespace, in projects 04 and 12)."""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
W2 = '/home/claude/grh/levent/rename2'; P3 = '/home/claude/grh/levent/pr3review/mine'
sc = list(csv.DictReader(open(REPO + '/names/scoped.tsv', encoding='utf-8', newline=''), delimiter='\t', quoting=csv.QUOTE_NONE))
s12 = {r['original']: r['readable'] for r in sc if r['project'] == 'project-12'}
code2word, ev = load_ids(); M = load_master()
ent = pickle.load(open(P3 + '/entities.pkl', 'rb')); loc = pickle.load(open(P3 + '/loc.pkl', 'rb'))
# base names per project-12 copy: master entries located in project 12, by release name (and prefixes)
rel12 = collections.defaultdict(set); relo = collections.defaultdict(set)
for b, d in M.items():
    bs = b.split('.'); os_ = d['orig'].split('.')
    if len(bs) != len(os_): continue
    for k in range(1, len(bs) + 1):
        if 'project-12' in d['loc']: rel12['.'.join(os_[:k])].add('.'.join(bs[:k]))
        if any(p != 'project-12' for p in d['loc']): relo['.'.join(os_[:k])].add('.'.join(bs[:k]))
pickle.dump(dict(rel12={k: sorted(v) for k, v in rel12.items()}, relo={k: sorted(v) for k, v in relo.items()}), open(W2 + '/data/relmap12.pkl', 'wb'))
shared = []; only = []
for rel_, e in sorted(ent.items()):
    c = rel_.split('.')[-1]
    if c in s12 and s12[c] in e['final']:
        (shared if len(e['proj']) > 1 else only).append(rel_)
NS = 'w439130.w469703'
with open(W2 + '/data/scoped-follow.tsv', 'w', encoding='utf-8') as f:
    f.write('release_name\tbase_name_in_project_12\tbase_name_elsewhere\tword_in_project_12\n')
    n = 0
    for r in shared:
        if r == NS: continue
        b12 = [b for b in rel12.get(r, ()) if b.rpartition('.')[2] == s12[r.split('.')[-1]]]
        bo = [b for b in relo.get(r, ()) if b.rpartition('.')[2] != s12[r.split('.')[-1]]]
        if len(b12) != 1 or len(bo) != 1: print('  not resolved:', r, rel12.get(r), relo.get(r)); continue
        f.write(f'{r}\t{b12[0]}\t{bo[0]}\t{s12[r.split(".")[-1]]}\n'); n += 1
print('shared declarations that follow the other projects:', n, 'of', len(shared) - 1)
# ---- packet h-39
PM = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv', encoding='utf-8'))
BRIEF = open(W2 + '/tool/brief2.md', encoding='utf-8').read()
out = f'{W2}/out/h-39.tsv'; kf = f'{W2}/packets/h-39.keys'
md = ['''### Words of project 12 (`12-four-term-equation`)

The readable edition has 17 words that apply only inside project 12. They were chosen by a reviewer for the
four-term-equation development there (namespaces `Arithmetic.FourTermSeventhPowers` and
`Arithmetic.FourTermEighthPowers`), but each replaces a code everywhere in the project, so other declarations of
project 12 with the same code carry them too. The items below are all the declarations and namespaces that exist only
in project 12 and carry one of these words. Most of those inside the two four-term namespaces are the declarations the
words were written for: confirm that, or rename. Those in other namespaces (`Arithmetic.LevelSeven`,
`Arithmetic.TwoAdicEighthPowers`) need the same judgement as everywhere else: is the word true of the item?
''']
keys = []
for r in only:
    e = ent[r]; fq = sorted(e['fq'])[0]; l = loc.get(r)
    if e['leaf'] and l:
        md.append(f"- `decl:{fq}`  ({'/'.join(sorted(e['kinds']))}; project 12 only; the dictionary's general word for this code is `{code2word.get(r.split('.')[-1])}`)\n  - source: `{REPO}/projects/{PM[l[0]]}/src/{l[1]}.lean` lines {l[2]}-{l[3]}")
        keys.append(('decl:' + fq, r))
    else:
        md.append(f"- `ns:{fq}`  (namespace with {e['members']} declarations; project 12 only)\n  - files: `{REPO}/projects/12-four-term-equation/src/P/DiophantineApplications/DirectionalValuations/` and `.../PadicValuationGraphs/`")
        keys.append(('ns:' + fq, r))
md.append(f'''
One namespace exists in two projects under two names: it is `Arithmetic.FourTermSeventhPowers` in project 12 (423
declarations) and `Arithmetic.ChildParentTheory` in project 04 (`04-bombieri-lang-heights-hypersurfaces`, 17 declarations,
all in `{REPO}/projects/04-bombieri-lang-heights-hypersurfaces/src/P/DiophantineApplications/PadicValuationGraphs/Complex.lean`;
project 12 has a file of the same path). Compare the two: if the project-04 declarations are the same as those of project
12, the namespace should have one name in both projects. Decide what the project-04 namespace should be called (the key
is its project-04 name) and say in the reason whether the two copies agree.

- `ns:Arithmetic.ChildParentTheory`  (namespace with 17 declarations in project 04; `Arithmetic.FourTermSeventhPowers` in project 12)
- `ns:Arithmetic.FourTermSeventhPowers`  (namespace with 423 declarations in project 12; keep, or give the name that fits both projects)
''')
keys += [('ns:Arithmetic.ChildParentTheory', NS + '@04'), ('ns:Arithmetic.FourTermSeventhPowers', NS + '@12')]
with open(f'{W2}/packets/h-39.md', 'w', encoding='utf-8') as f:
    f.write(BRIEF.replace('{OUT}', out).replace('{KEYS}', kf).replace('{TITLE}', 'packet h-39: the words of project 12').replace('{N}', str(len(keys))))
    f.write('\n\n## Items\n\n' + '\n'.join(md))
open(kf, 'w', encoding='utf-8').write('\n'.join(k for k, r in keys) + '\n')
with open(f'{W2}/packets/h-39.keymap.tsv', 'w', encoding='utf-8') as f:
    for k, r in keys: f.write(f'{k}\t{r}\n')
print('h-39:', len(keys), 'items')
