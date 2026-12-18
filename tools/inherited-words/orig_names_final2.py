#!/usr/bin/env python3
"""The release name of every constant and module of one project, keyed by its FINAL name, for the explorer.

Every constant of the extraction of the edited release (the v2 run, release names) is carried through the edition's
words, the first layout (private names carry their module) and the final renaming. Names that Lean generates from
other names (instances without a name, macro helpers, and whatever hangs below them) come out differently in the
final build; those are matched by position instead: same module, kind and source lines, then by parent.
The result is checked against the extraction of the final build, and the mappings are printed only if the check
holds; otherwise the program reports why on stderr and ends with status 1, having printed no mapping:
  * both extractions are there and not empty. Where a project has several extraction files (one for each proof
    file), every record of a constant is kept, not the last one read: a declaration that stands in two files which
    different proofs import has two places, and the two builds must have it of one kind and at the same places;
  * every constant of the final build gets a release name and every constant of the release is found, each once;
    no two constants of the release come to one final name. The one exception is what edits/edits.patch changed: a
    constant without a counterpart must be, or hang below, a declaration that has lines written by the patch (a
    lemma the edit added, the helper constants of a proof it replaced);
  * no match is of another kind, and none sits on other lines or in another module, except in an edited
    file or for one of the declarations listed in declared-twice.tsv: a theorem that stands in two files which no
    proof imports together, so that each build's extraction records one of them. The table gives the two files and
    the lines, and the repository must have the declaration, under its full name, at both;
  * only names that Lean generates (an instance without a name, a helper of a macro or a notation, a hygienic name)
    are matched by position, each with one of the same kind of generated name, in the same module, of the same kind,
    on the same lines; none is paired by the order of the names. That a name is generated is not taken from how it
    begins: in the release it must be put together from other names (it has a code of the release, or the name of
    its module, inside it, where a name somebody wrote is one code or a word left as it is), and in the final build
    it must not be written anywhere on the lines of its declaration in the repository's file. A declaration
    somebody named is matched by the name the map gives it or not at all, and what hangs below a generated name is
    matched only if kind and place agree;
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
    out = {}; allrec = collections.defaultdict(set); files = sorted(glob.glob(pat))
    if not files: sys.exit(f'FAILED: no extraction at {pat}: nothing can be matched, and no mapping is printed')
    for x in files:
        names = None; consts = []
        for l in subprocess.run(['zstd', '-dc', x], capture_output=True, check=True).stdout.decode().splitlines():
            o = json.loads(l)
            if 'names' in o: names = o['names']
            elif 'i' in o and 'm' in o: consts.append(o)
        for c in consts:
            nm = names[c['i']]; rec = (c['m'], c['k'], tuple(c['r'][i] for i in (0, 2)) if 'r' in c else None)
            allrec[nm].add(rec); out.setdefault(nm, rec)       # every record is kept; the first one read stands for the name where one is needed
    if not out: sys.exit(f'FAILED: the extraction at {pat} has no constant: no mapping is printed')
    return out, allrec
edited = set(subprocess.run(['python3', W2 + '/tool/edited_final2.py', P, TAG], capture_output=True, text=True, check=True).stdout.split())
(rel, rel_all), (fin, fin_all) = read(f'{L}/v2/results/{P}/explore/extract*.jsonl.zst'), read(f'{L}/v6/results/{P}/explore/extract*.jsonl.zst')
allmods = {}                                         # final module -> release module (names/final-modules.tsv)
for l in list(open(f'{NAMES}/final-modules.tsv', encoding='utf-8'))[1:]:
    rm, path = l.split('\t')[:2]; allmods[path[:-5].replace('/', '.')] = rm
# the declarations that stand in two files which no proof imports together (release name; the two release modules, lines)
from stage import table
TWICE = {r['release_name']: {(r['release_module_1'], r['lines_1']), (r['release_module_2'], r['lines_2'])}
         for r in table(W2 + '/data/declared-twice.tsv', ['release_name', 'release_module_1', 'lines_1', 'release_module_2', 'lines_2', 'note'])}
out = {}; mods = {}
for n, recs in rel_all.items():
    for m, k, r in recs: mods[finmod(m)] = m
bad_pos = 0; rel_left = {}; byname = 0; badex = []; bad_kind = 0; aux_moved = 0; collide = []
def check(n, f):
    """A match of two constants: they must be of one kind and stand at the same places, that is in the same modules on
    the same lines. A constant has more than one place when it has more than one record (see above); then the sets of
    places must be the same. What is not so is counted here and decides at the end whether any mapping is printed."""
    global bad_kind, aux_moved, bad_pos
    A = rel_all[n]; B = fin_all[f]
    if len({k for _, k, _ in A} | {k for _, k, _ in B}) != 1: bad_kind += 1; return
    PA = {(finmod(m), r) for m, _, r in A if r is not None}; PB = {(m, r) for m, _, r in B if r is not None}
    if PA != PB: bad_pos += 1; badex.append((n, f, PA, PB))
    elif not PA and {finmod(m) for m, _, _ in A} != {m for m, _, _ in B}: aux_moved += 1     # without source lines: made where it was first needed (equation lemmas, congruence lemmas), in another module
for n, (m, k, r) in rel.items():
    f = final(n, m)
    if f in fin:
        if f in out: collide.append((f, out[f], n)); continue       # two constants of the release come to one final name
        byname += 1; out[f] = n; check(n, f)
    else: rel_left[n] = (finmod(m), k, r)
fin_left = {f: v for f, v in fin.items() if f not in out}
# by position: same final module, kind and lines, when exactly one on each side. Only for names that Lean generates
# from other names or from the module, which the renaming therefore cannot spell; a declaration somebody named is
# matched by the name the map gives it, or it stays unmatched and the check fails.
MARKS = ('___macroRules_', '___unexpand_', '___elabRules_', '___macro_', '___delab_', '___aux_')
def generated(x):
    """The kind of generated name x is, or None for a name somebody wrote."""
    m_ = PRIV.match(x); body = m_.group(3) if m_ else x
    if '._@.' in body and '._hyg' in body: return 'hygienic'
    for mk in MARKS:
        if mk in body: return mk
    last = re.findall(r'«[^»]*»|[^.«]+', body)[-1]
    if re.match(r'^inst(?:[A-Z_]|$)', last): return 'instance'
    if re.match(r'^«?term', last): return 'notation'
    return None
def last_component(x):
    m_ = PRIV.match(x); return re.findall(r'«[^»]*»|[^.«]+', m_.group(3) if m_ else x)[-1]
from shape import code_only                      # the lexer of shape.py: comments, strings and characters blanked, lines kept
_src = {}
def read_source(path):
    """The lines of a Lean file as code: what stands in a comment, a string or a character is blanked, so that a
    declaration that is commented out is none; and the marks « » are taken off, so that a name written between them
    reads as the name it is. Every test below that asks what a file declares or writes goes through this."""
    return code_only(open(path, encoding='utf-8').read()).replace('«', '').replace('»', '').split('\n')
def source(mod, lines):
    """The code on those lines (the first line is 1) of the repository's file of a final module, or None."""
    if mod not in _src:
        f_ = f'{REPO}/projects/{PD_[P]}/src/{mod.replace(".", "/")}.lean'
        _src[mod] = read_source(f_) if os.path.isfile(f_) and not os.path.islink(f_) else None
    return None if _src[mod] is None or lines is None else '\n'.join(_src[mod][lines[0] - 1:lines[1]])
CODE = r'[A-Za-z]\d{6}'
def gen_rel(n):
    """Is the release name n generated? Not by its beginning alone: it must be put together from other names, so it
    has a code of the release, or the name of its module, inside it and is more than one code."""
    g = generated(n)
    if g in (None, 'hygienic'): return g
    last = last_component(n)
    return g if (re.search(CODE, last) or re.search(r'[A-Z]_M\d{5}', last)) and not re.fullmatch(CODE, last) else None      # P_M12345, Q_M12345: a module
def gen_fin(f):
    """Is the name f of the final build generated? Not by its beginning alone: it must not be written in the code on the lines of
    its declaration in the repository's file (`theorem termGt` is written there; `termNatPolyX`, made by a notation,
    and the name Lean gives an instance without one, are not)."""
    g = generated(f)
    if g in (None, 'hygienic'): return g
    text = source(fin[f][0], fin[f][2])
    if text is None: return None
    return None if re.search(r"(?<![A-Za-z0-9_'!?])" + re.escape(last_component(f).strip('«»')) + r"(?![A-Za-z0-9_'!?])", text) else g      # written there, with or without « »
ia = collections.defaultdict(list); ib = collections.defaultdict(list)
for n, v in rel_left.items():
    if v[2] is not None and gen_rel(n): ia[v].append(n)
for f, v in fin_left.items():
    if v[2] is not None and gen_fin(f): ib[v].append(f)
bypos = 0; amb = 0; pairs = {}
guessed = 0
def shape(x):
    t = x.rsplit('.', 1)[-1]
    for mk in ('___macroRules_', '___unexpand_', '___elabRules_', '___macro_', '___delab_', '___aux_'):
        if mk in t: return (mk, re.search(r'_(\d+)$', t).group(1) if re.search(r'_(\d+)$', t) else '')
    return ('', 'inst' if t.startswith('inst') else t)
def helper(x):               # the kind of generated name only: a notation whose word was renamed makes helpers whose names carry the word
    mk, rest = shape(x); return (generated(x), rest if mk else '')
for key, fs in ib.items():
    ns = ia.get(key, [])
    if len(fs) == 1 and len(ns) == 1:
        if generated(fs[0]) == generated(ns[0]): pairs[fs[0]] = ns[0]      # one on each side, and the same kind of generated name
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
for f, n in pairs.items(): out[f] = n; bypos += 1; fin_left.pop(f); rel_left.pop(n); check(n, f)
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
            if cand in rel_left: out[f] = cand; byparent += 1; fin_left.pop(f); rel_left.pop(cand); check(cand, f)      # kind and place must agree
            break
# what is left without source lines: one on each side in a module, of the same kind (names that embed a hash of the module)
ja = collections.defaultdict(list); jb = collections.defaultdict(list)
for n, v in rel_left.items():
    if generated(n) == 'hygienic': ja[v].append(n)
for f, v in fin_left.items():
    if generated(f) == 'hygienic': jb[v].append(f)
bylast = 0
for key, fs in jb.items():
    ns = ja.get(key, [])
    if len(fs) == 1 and len(ns) == 1: out[fs[0]] = ns[0]; bylast += 1; fin_left.pop(fs[0]); rel_left.pop(ns[0]); check(ns[0], fs[0])
badmod = sum(1 for fm, m in mods.items() if allmods.get(fm, fm) != m)
# ---- the check: what must hold before any mapping is printed
# a declaration as Lean reads it: attributes, modifiers, the keyword and the name, with any white space or line breaks between them
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t\n]*)*((?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t\n]+)*)"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)[ \t\n]+([^\s:({\[⦃]+)", re.M)
def declared_at(mod, lines, name):
    """Does the repository's file of that module declare this name, as a theorem that is not private, on exactly those
    lines (the first line is 1)? The first declaration that begins on them must be a `theorem` or `lemma` without
    `private` and have this full name: the namespaces open at that line, read from the `namespace`, `section` and
    `end` lines above it, followed by the name as it is written there."""
    text = source(mod, lines)
    if text is None: return False
    m_ = DECL.search(text)
    if m_ is None or m_.group(2) not in ('theorem', 'lemma') or 'private' in m_.group(1).split(): return False
    stack = []                                           # (keyword, name) of what is open above the declaration
    for l in _src[mod][:lines[0] - 1 + text[:m_.start()].count('\n')]:
        o_ = re.match(r'^(namespace|section)(?:[ \t]+(\S+))?[ \t]*(?:--.*)?$', l); e_ = re.match(r'^end(?:[ \t]+(\S+))?[ \t]*(?:--.*)?$', l)
        if o_: stack.append((o_.group(1), o_.group(2) or ''))
        elif e_:
            if not stack or stack[-1][1] != (e_.group(1) or ''): return False      # not the plain nesting this reading understands
            stack.pop()
    written = m_.group(3)
    full = written[len('_root_.'):] if written.startswith('_root_.') else '.'.join([n_ for k_, n_ in stack if k_ == 'namespace'] + [written])
    x_ = PRIV.match(name); return full == (x_.group(3) if x_ else name)
# declared twice: only the declarations of declared-twice.tsv (release name; the two release modules with their lines),
# and only if the repository has the declaration, under its full name, at both places, on the lines the builds give
def differs(x): return {mod for mod, _ in x[2] ^ x[3]}         # the modules of the places that one build has and the other has not
def listed_twice(x):
    n, f, PA, PB = x; places = PA | PB
    return (n in TWICE and len(places) == 2 and {k for _, k, _ in rel_all[n]} | {k for _, k, _ in fin_all[f]} == {'thm'}
            and {(allmods.get(mod, mod), f'{r[0]}-{r[1]}') for mod, r in places} == TWICE[n]
            and all(declared_at(mod, r, f) for mod, r in places))
twice = [x for x in badex if not differs(x) <= edited and listed_twice(x)]
moved = [x for x in badex if not differs(x) <= edited and x not in twice]
# what the patch wrote: for each edited file of this project (by its final module), the lines of the file that are the
# patch's. The patch is in the layout and the names of before the final renaming, which moves files and keeps lines.
added = collections.defaultdict(set); cur = None; old_left = new_left = 0; line_no = 0
for l in open(REPO + '/edits/edits.patch', encoding='utf-8'):
    l = l.rstrip('\n')
    if old_left > 0 or new_left > 0:                    # inside a hunk
        if l.startswith('+'):
            if cur: added[cur].add(line_no)
            new_left -= 1; line_no += 1
        elif l.startswith('-'): old_left -= 1
        elif l.startswith('\\'): pass
        else: old_left -= 1; new_left -= 1; line_no += 1
        continue
    h = re.match(r'^@@ -\d+(?:,(\d+))? \+(\d+)(?:,(\d+))? @@', l)
    if h: old_left = int(h.group(1) or 1); new_left = int(h.group(3) or 1); line_no = int(h.group(2)); continue
    if l.startswith('+++ '):
        x_ = re.match(r'^\+\+\+ b/projects/' + re.escape(PD_[P]) + r'/src/(.*)\.lean$', l)
        cur = mm.get(x_.group(1).replace('/', '.'), x_.group(1).replace('/', '.')) if x_ else None
assert set(added) == edited, (sorted(added), sorted(edited))
def patched(mod, lines): return lines is not None and any(i in added.get(mod, ()) for i in range(lines[0], lines[1] + 1))
def above(x, table):          # x or the nearest name above it that has source lines, in fin or in rel
    pf, body = split(x); ps = body.split('.')
    for i in range(len(ps), 0, -1):
        g = pf + '.'.join(ps[:i])
        if g in table and table[g][2] is not None: return g
    return None
def all_patched(g):           # every place the final build records for g has lines the patch wrote; the modules of those places, or None
    places = {(m, r) for m, _, r in fin_all[g] if r is not None}
    return {m for m, _ in places} if places and all(patched(m, r) for m, r in places) else None
def fin_touched(f):           # a constant of the final build without a counterpart: is it, or hangs it below, a declaration the patch wrote, at every place it is recorded?
    g = above(f, fin)
    if g is None: return False
    mods_ = all_patched(g); return mods_ is not None and {m for m, _, _ in fin_all[f]} <= mods_
def rel_touched(n):           # a constant of the release that is not found: does it hang below a declaration whose final text the patch wrote, at every place?
    g = above(n, rel)
    if g is None: return False
    fg = final(g, rel[g][0])
    if fg not in fin or out.get(fg) != g: return False
    mods_ = all_patched(fg); return mods_ is not None and {finmod(m) for m, _, _ in rel_all[n]} <= mods_
stray_fin = {f: v for f, v in fin_left.items() if not fin_touched(f)}; stray_rel = {n: v for n, v in rel_left.items() if not rel_touched(n)}
given = collections.Counter(out.values()); dup = sorted(n for n, c in given.items() if c > 1)
lost = sorted(n for n in rel if n not in given and n not in rel_left)       # neither matched nor left over: it must not happen
failures = []
if collide: failures.append(f'{len(collide)} constants of the release come to a final name that another one already has, e.g. {collide[:2]}')
if lost: failures.append(f'{len(lost)} constants of the release are neither matched nor reported as left over, e.g. {lost[:3]}')
if stray_fin: failures.append(f'{len(stray_fin)} constants of the final build have no release name and are not of a declaration the patch of edits wrote, e.g. {sorted(stray_fin)[:3]}')
if stray_rel: failures.append(f'{len(stray_rel)} constants of the release are not found and are not of a declaration the patch of edits wrote, e.g. {sorted(stray_rel)[:3]}')
if dup: failures.append(f'{len(dup)} release names are given to more than one constant, e.g. {dup[:3]}')
if bad_kind: failures.append(f'{bad_kind} name matches are of another kind')
if moved: failures.append(f'{len(moved)} name matches outside the edited files sit on other lines or in another module, and are not a declaration of declared-twice.tsv that the repository has at both places, e.g. {[x[1] for x in moved[:3]]}')
if guessed: failures.append(f'{guessed} constants on the same lines could be paired only by the order of their names')
if badmod: failures.append(f'{badmod} module paths disagree with names/final-modules.tsv')
if not failures:
    for (fm, m) in sorted(allmods.items()):
        if fm != m: print(f'm\t{fm}\t{m}')
    for f, n in sorted(out.items()):
        if f != n: print(f'c\t{f}\t{n}')
_files = set().union(*[differs(x) for x in badex]) if badex else set()
_multi = sum(1 for f, recs in fin_all.items() if len({(m, r) for m, _, r in recs if r is not None}) > 1)
print(f'{P}: {len(fin)} constants in the final build, {len(rel)} in the build of the release; matched by name {byname}, '
      f'by position {bypos} ({amb} of them several on the same lines, told apart by the kind of helper; {guessed} paired in name order), by parent {byparent}, as the one left in its module {bylast}; modules whose path disagrees with final-modules.tsv {badmod}; without a release name {len(fin_left)}; '
      f'release constants not found {len(rel_left)}; matches of another kind {bad_kind}, at other places {bad_pos} in {len(_files)} files (edited: {sorted(_files & edited)}; others: {sorted(_files - edited)[:5]}), generated lemmas made in another module {aux_moved}; constants with more than one place {_multi}; modules {len(mods)}', file=sys.stderr)
for f in sorted(fin_left)[:8]: print('   final only:', f, fin_left[f], file=sys.stderr)
for n in sorted(rel_left)[:8]: print('   release only:', n, rel_left[n], file=sys.stderr)
for x in twice[:8]: print('   declared in two files:', x[1], x[2], x[3], file=sys.stderr)
if failures:
    for x in failures: print('FAILED:', x, file=sys.stderr)
    print(f'{P}: the build does not correspond to the tree of {TAG}; no mapping was printed', file=sys.stderr); sys.exit(1)
