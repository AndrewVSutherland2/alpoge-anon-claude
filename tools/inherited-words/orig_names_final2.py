#!/usr/bin/env python3
"""The release name of every constant and module of one project, keyed by its FINAL name, for the explorer.

Every constant of the extraction of the edited release (the v2 run, release names) is carried through the edition's
words, the first layout (private names carry their module) and the final renaming. Names that Lean generates from
other names (instances without a name, macro helpers, and whatever hangs below them) come out differently in the
final build; those are matched by position instead: same module, kind and source lines, then by parent.
The result is checked against the extraction of the final build, and the mappings are printed only if the check
holds; otherwise the program reports why on stderr and ends with status 1, having printed no mapping:
  * both extractions are there and not empty;
  * every constant of the final build gets a release name and every constant of the release is found, each once,
    except in the files changed by edits/edits.patch, where an edited proof has other helper constants; no two
    constants of the release come to one final name;
  * no name-based match is of another kind, and none sits on other lines or in another module, except in an edited
    file or where the repository declares that name twice, in two different files, on exactly the lines the two
    builds give (one declaration in two files that no proof imports together: each build's extraction records one);
  * constants matched by position are told apart by their lines and the kind of helper they are; none is paired by
    the order of the names;
  * the module paths agree with names/final-modules.tsv.

usage: orig_names_final2.py <project> <tag> > out.tsv      (lines: kind <TAB> final name <TAB> release name; report on stderr)

v6 copy of rename/tool/orig_names_final.py (17 Dec, inherited-words pass). Differences: the names/ tables of the
worktree rename2/wt, the name map of the regeneration whose tag is given (rename2/trees/<tag>/.map.pkl) and the namer of rename2/tool (run_project.build_namer,
which still imports the December common.py), edited files from edited_final2.py, and the final build is the v6 run
(levent/v6/results) instead of v5. The matching and the report are unchanged."""
import sys, glob, json, subprocess, collections
sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/alpoge-explorer/tools')
sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')      # rename2's run_project/rename first; common.py is December's
from common import *
from run_project import build_namer
from readable import Edition
from tagdirs import checked_tag, tag_map
if len(sys.argv) != 3: sys.exit('usage: orig_names_final2.py <project> <tag>')
P = sys.argv[1]; TAG = checked_tag(sys.argv[2]); L = '/home/claude/grh/levent'; REPO = '/home/claude/grh/levent/rename2/wt'; NAMES = REPO + '/names'
W2 = '/home/claude/grh/levent/rename2'
PD_ = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv', encoding='utf-8'))
if P not in PD_: sys.exit(f'refused: {P!r} is not one of the projects of tools/projects.tsv')
ed = Edition(NAMES, P)
lay = dict(l.rstrip('\n').split('\t') for l in list(open(f'{NAMES}/directory-layout.tsv'))[1:])
mp = pickle.load(open(tag_map(TAG), 'rb')); pre = {k: v[0] for k, v in mp['pre'].items()}
N = build_namer(P, pre, {})[0]; mm = mp['modmap'].get(P, {})
PRIV = re.compile(r'^_private\.((?:[A-Za-z0-9_]+\.)*?[A-Za-z0-9_]+)\.(\d+)\.(.*)$')
def oldmod(m): e = ed.module(m); return lay.get(e, e)
def finmod(m): o = oldmod(m); return mm.get(o, o)
def final(n, m):
    r = ed.name(n, m); x = PRIV.match(r)
    if x: return f'_private.{finmod(x.group(1)) if x.group(1) == m else mm.get(lay.get(x.group(1), x.group(1)), lay.get(x.group(1), x.group(1)))}.{x.group(2)}.{N.rename(x.group(3))}'
    return N.rename(r)
def read(pat):
    out = {}; files = sorted(glob.glob(pat))
    if not files: sys.exit(f'FAILED: no extraction at {pat}: nothing can be matched, and no mapping is printed')
    for x in files:
        names = None; consts = []
        for l in subprocess.run(['zstd', '-dc', x], capture_output=True, check=True).stdout.decode().splitlines():
            o = json.loads(l)
            if 'names' in o: names = o['names']
            elif 'i' in o and 'm' in o: consts.append(o)
        for c in consts: out[names[c['i']]] = (c['m'], c['k'], tuple(c['r'][i] for i in (0, 2)) if 'r' in c else None)
    if not out: sys.exit(f'FAILED: the extraction at {pat} has no constant: no mapping is printed')
    return out
edited = set(subprocess.run(['python3', W2 + '/tool/edited_final2.py', P, TAG], capture_output=True, text=True, check=True).stdout.split())
rel = read(f'{L}/v2/results/{P}/explore/extract*.jsonl.zst'); fin = read(f'{L}/v6/results/{P}/explore/extract*.jsonl.zst')
out = {}; mods = {}
for n, (m, k, r) in rel.items():
    mods[finmod(m)] = m
bad_pos = 0; rel_left = {}; byname = 0; badex = []; bad_kind = 0; aux_moved = 0; collide = []
for n, (m, k, r) in rel.items():
    f = final(n, m)
    if f in fin:
        if f in out: collide.append((f, out[f], n)); continue       # two constants of the release come to one final name
        byname += 1; out[f] = n
        fm, fk, fr = fin[f]
        if fk != k: bad_kind += 1
        elif r is None and fr is None:
            if fm != finmod(m): aux_moved += 1          # generated on demand (equation lemmas, congruence lemmas): made in another module
        elif fm != finmod(m) or r != fr:
            bad_pos += 1; badex.append((n, f, (finmod(m), k, r), fin[f]))
    else: rel_left[n] = (finmod(m), k, r)
fin_left = {f: v for f, v in fin.items() if f not in out}
# by position: same final module, kind and lines, when exactly one on each side
ia = collections.defaultdict(list); ib = collections.defaultdict(list)
for n, v in rel_left.items():
    if v[2] is not None: ia[v].append(n)
for f, v in fin_left.items():
    if v[2] is not None: ib[v].append(f)
bypos = 0; amb = 0; pairs = {}
guessed = 0
def shape(x):
    t = x.rsplit('.', 1)[-1]
    for mk in ('___macroRules_', '___unexpand_', '___elabRules_', '___macro_', '___delab_', '___aux_'):
        if mk in t: return (mk, re.search(r'_(\d+)$', t).group(1) if re.search(r'_(\d+)$', t) else '')
    return ('', 'inst' if t.startswith('inst') else t)
def helper(x):               # the kind of helper only: a notation whose word was renamed makes helpers whose names carry the word
    mk, rest = shape(x); return (mk, rest if mk or rest == 'inst' else '')
for key, fs in ib.items():
    ns = ia.get(key, [])
    if len(fs) == 1 and len(ns) == 1: pairs[fs[0]] = ns[0]
    elif len(fs) == len(ns) and len(fs) > 1:
        # several generated on the same lines (a notation makes a macro and an unexpander): pair by what kind of helper each is
        sf = collections.defaultdict(list); sn = collections.defaultdict(list)
        for f in fs: sf[shape(f)].append(f)
        for n in ns: sn[shape(n)].append(n)
        if not (set(sf) == set(sn) and all(len(v) == 1 for v in sf.values()) and all(len(v) == 1 for v in sn.values())):
            sf = collections.defaultdict(list); sn = collections.defaultdict(list)
            for f in fs: sf[helper(f)].append(f)
            for n in ns: sn[helper(n)].append(n)
        if set(sf) == set(sn) and all(len(v) == 1 for v in sf.values()) and all(len(v) == 1 for v in sn.values()):
            for k_ in sf: pairs[sf[k_][0]] = sn[k_][0]
            amb += len(fs)
        else:
            for f, n in zip(sorted(fs), sorted(ns)): pairs[f] = n
            guessed += len(fs)
for f, n in pairs.items(): out[f] = n; bypos += 1; fin_left.pop(f); rel_left.pop(n)
# by parent: what hangs below a positionally matched name (its equation lemmas, matchers, proofs, projections)
def split(x):
    m = PRIV.match(x); return (f'_private.{m.group(1)}.{m.group(2)}.', m.group(3)) if m else ('', x)
def relpriv(prefix):          # the private prefix of a final name -> that of the release
    if not prefix: return ''
    m = re.match(r'^_private\.(.*)\.(\d+)\.$', prefix); return f'_private.{mods.get(m.group(1), m.group(1))}.{m.group(2)}.'
byparent = 0; fp = {split(f)[1]: split(n)[1] for f, n in pairs.items()}
for f in list(fin_left):
    pf, body = split(f); ps = body.split('.')
    for i in range(len(ps) - 1, 0, -1):
        par = '.'.join(ps[:i])
        if par in fp:
            cand = relpriv(pf) + fp[par] + '.' + '.'.join(ps[i:])
            if cand in rel_left: out[f] = cand; byparent += 1; fin_left.pop(f); rel_left.pop(cand)
            break
# what is left without source lines: one on each side in a module, of the same kind (names that embed a hash of the module)
ja = collections.defaultdict(list); jb = collections.defaultdict(list)
for n, v in rel_left.items(): ja[v].append(n)
for f, v in fin_left.items(): jb[v].append(f)
bylast = 0
for key, fs in jb.items():
    ns = ja.get(key, [])
    if len(fs) == 1 and len(ns) == 1: out[fs[0]] = ns[0]; bylast += 1; fin_left.pop(fs[0]); rel_left.pop(ns[0])
allmods = {}
for l in list(open(f'{NAMES}/final-modules.tsv', encoding='utf-8'))[1:]:
    rm, path = l.split('\t')[:2]; allmods[path[:-5].replace('/', '.')] = rm
badmod = sum(1 for fm, m in mods.items() if allmods.get(fm, fm) != m)
# ---- the check: what must hold before any mapping is printed
DECL = re.compile(r"^[ \t]*(?:@\[[^\]\n]*\][ \t\n]*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t]+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)[ \t]+([^\s:({\[⦃]+)", re.M)
def declared_at(mod, lines, name):
    """Does the repository's file of that module declare this name on exactly those lines (the first line is 1)? The
    first declaration that begins on them must be of this name, written out in full or by its last components."""
    f = f'{REPO}/projects/{PD_[P]}/src/{mod.replace(".", "/")}.lean'
    if lines is None or os.path.islink(f) or not os.path.isfile(f): return False
    m_ = DECL.search('\n'.join(open(f, encoding='utf-8').read().split('\n')[lines[0] - 1:lines[1]]))
    x_ = PRIV.match(name); body = x_.group(3) if x_ else name
    return m_ is not None and (body == m_.group(1) or body.endswith('.' + m_.group(1)))
# declared twice: in two different files, and the repository has the declaration at both places, on the lines each build gives
twice = [x for x in badex if x[3][0] not in edited and x[2][0] != x[3][0] and declared_at(x[2][0], x[2][2], x[1]) and declared_at(x[3][0], x[3][2], x[1])]
moved = [x for x in badex if x[3][0] not in edited and x not in twice]
stray_fin = {f: v for f, v in fin_left.items() if v[0] not in edited}; stray_rel = {n: v for n, v in rel_left.items() if v[0] not in edited}
given = collections.Counter(out.values()); dup = sorted(n for n, c in given.items() if c > 1)
lost = sorted(n for n in rel if n not in given and n not in rel_left)       # neither matched nor left over: it must not happen
failures = []
if collide: failures.append(f'{len(collide)} constants of the release come to a final name that another one already has, e.g. {collide[:2]}')
if lost: failures.append(f'{len(lost)} constants of the release are neither matched nor reported as left over, e.g. {lost[:3]}')
if stray_fin: failures.append(f'{len(stray_fin)} constants of the final build outside the edited files have no release name, e.g. {sorted(stray_fin)[:3]}')
if stray_rel: failures.append(f'{len(stray_rel)} constants of the release outside the edited files are not found, e.g. {sorted(stray_rel)[:3]}')
if dup: failures.append(f'{len(dup)} release names are given to more than one constant, e.g. {dup[:3]}')
if bad_kind: failures.append(f'{bad_kind} name matches are of another kind')
if moved: failures.append(f'{len(moved)} name matches outside the edited files sit on other lines or in another module, and the repository does not declare the name there too, e.g. {[x[1] for x in moved[:3]]}')
if guessed: failures.append(f'{guessed} constants on the same lines could be paired only by the order of their names')
if badmod: failures.append(f'{badmod} module paths disagree with names/final-modules.tsv')
if not failures:
    for (fm, m) in sorted(allmods.items()):
        if fm != m: print(f'm\t{fm}\t{m}')
    for f, n in sorted(out.items()):
        if f != n: print(f'c\t{f}\t{n}')
print(f'{P}: {len(fin)} constants in the final build, {len(rel)} in the build of the release; matched by name {byname}, '
      f'by position {bypos} ({amb} of them several on the same lines, told apart by the kind of helper; {guessed} paired in name order), by parent {byparent}, as the one left in its module {bylast}; modules whose path disagrees with final-modules.tsv {badmod}; without a release name {len(fin_left)}; '
      f'release constants not found {len(rel_left)}; name matches of another kind {bad_kind}, on different lines {bad_pos} in {len({x[3][0] for x in badex})} files (edited: {sorted({x[3][0] for x in badex} & edited)}; others: {sorted({x[3][0] for x in badex} - edited)[:5]}), generated lemmas made in another module {aux_moved}; modules {len(mods)}', file=sys.stderr)
for f in sorted(fin_left)[:8]: print('   final only:', f, fin_left[f], file=sys.stderr)
for n in sorted(rel_left)[:8]: print('   release only:', n, rel_left[n], file=sys.stderr)
for x in twice[:8]: print('   declared in two files:', x[1], x[2], x[3], file=sys.stderr)
if failures:
    for x in failures: print('FAILED:', x, file=sys.stderr)
    print(f'{P}: the build does not correspond to the tree of {TAG}; no mapping was printed', file=sys.stderr); sys.exit(1)
