"""Name tables after the review of inherited words: names/renames.tsv (the December rows with their qualified names
recomputed, plus a row for every decision of the review, every name that follows one, and the project-12 copies),
names/final-modules.tsv, and the per-project records of replacements (names/occurrences/).
Everything that can change from one regeneration to the next is taken from the regeneration whose tree is given by its
tag: the tree must verify against its seal (seal_tree.py --verify), which holds the hash of the map the tree was
regenerated with (trees/<tag>/.map.pkl, with the layout of the files and the tables of names read by hand inside it)
and of the record archives of all 15 projects. data/map-new.pkl and the layout files beside it are not read.
usage: gen_names2.py <output directory holding names/> <tag>"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool'); sys.path.insert(0, '/home/claude/grh/levent/rename2/tool')
from common import *
from rename import Namer
import shutil
W2 = '/home/claude/grh/levent/rename2'; WT = sys.argv[1]; OUT = WT + '/names'; os.makedirs(OUT, exist_ok=True)
if len(sys.argv) != 3: sys.exit('usage: gen_names2.py <output directory holding names/> <tag>')
from tagdirs import checked_tag, tag_map, lock_worktree
TAG = checked_tag(sys.argv[2], records=True)         # before anything of the tag is opened
lock_worktree(WT)                                    # the tables are written into this work tree, from its files: no copy into it meanwhile
import re, subprocess, csv, collections, contextlib, tempfile
# before anything is written: the tree of that tag verifies against its seal, and the seal holds the records of all 15 projects
_PD = [l.split('\t')[0] for l in open('/home/claude/alpoge-lean-readable/tools/projects.tsv', encoding='utf-8') if l.strip()]
r_ = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'seal_tree.py'), TAG, '--verify'], capture_output=True, text=True)
if r_.returncode: sys.exit(f'refused: trees/{TAG} does not verify against its seal: {r_.stderr.strip()}')
sealed = {l.rstrip('\n').split('  ', 1)[1] for l in open(f'{W2}/trees/{TAG}/.manifest', encoding='utf-8')}
sealed_hash = {l.rstrip('\n').split('  ', 1)[1]: l.split('  ', 1)[0] for l in open(f'{W2}/trees/{TAG}/.manifest', encoding='utf-8')}
if '@map' not in sealed: sys.exit(f'refused: the seal of trees/{TAG} does not hold its map (seal_tree.py {TAG})')
import hashlib, pickle as _pickle
_raw = open(tag_map(TAG), 'rb').read()      # read once: the bytes that have the sealed hash are the map that is used
if hashlib.sha256(_raw).hexdigest() != sealed_hash['@map']: sys.exit(f'refused: trees/{TAG}/.map.pkl is not the map that was sealed with the tree')
SEALED_MAP = _pickle.loads(_raw); del _raw
if not all(f'@occ/{p}.jsonl.gz' in sealed for p in _PD): sys.exit(f'refused: the seal of trees/{TAG} does not hold the records of all 15 projects (regen.sh {TAG} --record)')
# the work tree must hold this regeneration, and no other: with its lock held (above), the Lean files under
# projects/*/src are exactly the files of the manifest, each with its hash. Otherwise the tables and records of one
# regeneration would be written beside the sources of another (apply_tree.sh <tag> <work tree> comes first).
_dirs = dict(l.rstrip('\n').split('\t') for l in open(WT + '/tools/projects.tsv', encoding='utf-8') if l.strip())
if hashlib.sha256(open(WT + '/tools/projects.tsv', 'rb').read()).hexdigest() != sealed_hash['@tools/projects.tsv'] or sorted(_dirs) != sorted(_PD):
    sys.exit(f'refused: {WT}/tools/projects.tsv is not the table trees/{TAG} was sealed with')
def _stop_walk(e): raise e
_want = {k: v for k, v in sealed_hash.items() if not k.startswith('@')}; _have = {}; LEAN_FILES = []      # LEAN_FILES: every Lean file of the work tree, as verified here
for _part in (WT, WT + '/projects'):
    if os.path.islink(_part) or not os.path.isdir(_part): sys.exit(f'refused: {_part} is missing or is a symbolic link')
for _p, _d in _dirs.items():
    _top = f'{WT}/projects/{_d}/src'
    # nothing on the way to the sources is a link: neither the project directory nor src (a linked project directory
    # would be read here through the link and passed over by a walk of projects/)
    for _part in (f'{WT}/projects/{_d}', _top):
        if os.path.islink(_part) or not os.path.isdir(_part): sys.exit(f'refused: {_part} is missing or is a symbolic link')
    if os.path.realpath(_top) != os.path.join(os.path.realpath(WT), 'projects', _d, 'src'): sys.exit(f'refused: {_top} does not resolve inside its project')
    for _dp, _dn, _fn in os.walk(_top, onerror=_stop_walk):
        for _x in _dn + _fn:
            if os.path.islink(os.path.join(_dp, _x)): sys.exit(f'refused: a symbolic link in the work tree: {os.path.join(_dp, _x)}')
        for _x in _fn:
            if _x.endswith('.lean'):
                _f = os.path.join(_dp, _x); _have[_p + '/' + os.path.relpath(_f, _top)] = hashlib.sha256(open(_f, 'rb').read()).hexdigest(); LEAN_FILES.append(_f)
if _have != _want:
    _gone = sorted(set(_want) - set(_have)); _new = sorted(set(_have) - set(_want)); _chg = sorted(k for k in set(_want) & set(_have) if _want[k] != _have[k])
    sys.exit(f'refused: {WT} does not hold the sources of trees/{TAG} ({len(_gone)} files missing, {len(_new)} added, {len(_chg)} different, e.g. {(_gone + _new + _chg)[:3]}): '
             f'apply_tree.sh {TAG} {WT} first; no table was written')
print(f'the work tree holds trees/{TAG}: {len(_have)} Lean files, each with the hash of the seal')


@contextlib.contextmanager
def written(path, mode='w', **kw):
    """Open a file of its own beside path for writing and move it over path when the block ends without an error: a
    link standing at path is replaced, not followed, and a failure leaves what was there. The directory must be real."""
    d = os.path.dirname(os.path.abspath(path))
    if os.path.islink(d) or not os.path.isdir(d): sys.exit(f'refused: {d} is missing or is a symbolic link')
    fd, tmp = tempfile.mkstemp(prefix='.' + os.path.basename(path) + '.', dir=d)
    try:
        with os.fdopen(fd, mode, **kw) as f: yield f
        os.chmod(tmp, 0o644); os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp): os.unlink(tmp)
        raise
R = json.load(open(WORK + '/data/review.json'))
mp = SEALED_MAP; F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))      # the sealed map of this tree
M = load_master(); VAR = pickle.load(open(WORK + '/data/variants.pkl', 'rb'))
code2word, ev = load_ids(); word2code = {v: k for k, v in code2word.items()}
N0 = Namer({k: v[0] for k, v in F['pre'].items()}, {}); N1 = Namer({k: v[0] for k, v in mp['pre'].items()}, {})
member = {}
for n in M:
    ps = n.split('.')
    for i in range(1, len(ps)): member.setdefault('.'.join(ps[:i]), n)
def orig(n):
    d = M.get(n)
    if d: return d['orig']
    m = member.get(n)
    if m: return '.'.join(M[m]['orig'].split('.')[:len(n.split('.'))])
    p, _, w = n.rpartition('.')
    return (orig(p) + '.' if p else '') + word2code.get(w, w)
def short(prs): return ', '.join(p.replace('project-', '') for p in prs) if len(prs) <= 3 else f'{len(prs)} projects'
def variants(base, kind):
    vk = base if base in M else base.rpartition('.')[0] if kind == 'field' else base
    return ' | '.join(short(x[1]) for x in VAR[vk]) if vk in VAR else ''
# ---- names in descriptions: from the published tree (December names) to the new ones, where that is unambiguous
allkeys = set(M) | set(member) | {b for b, d in mp['dec'].items() if d['kind'] == 'field'} | {r['current_qualified_name'] for r in R}
old2new_q = {}; last = collections.defaultdict(set); suf = collections.defaultdict(set)
for n in allkeys:
    o, w = N0.rename(n), N1.rename(n)
    if o != w: old2new_q[o] = w
    ops, wps = o.split('.'), w.split('.')
    last[ops[-1]].add(wps[-1])
    for i in range(1, min(len(ops), 4)):
        if len(ops) - i >= 2: suf['.'.join(ops[i:])].add('.'.join(wps[i:]))
_TOK = re.compile(r"(?<![\w.'`])`?((?:[A-Za-z_][\w']*)(?:\.[A-Za-z_][\w']*)*)`?")
nsub = collections.Counter()
def fix_names(text):
    def sub(m):
        t = m.group(1); tick = m.group(0).startswith('`'); new = t
        if '.' in t:
            if t in old2new_q: new = old2new_q[t]
            elif len(suf.get(t, ())) == 1: new = next(iter(suf[t]))
        elif tick and re.search(r'[A-Z0-9_]', t[1:]) and len(last.get(t, ())) == 1: new = next(iter(last[t]))
        if new != t: nsub[(t, new)] += 1; return m.group(0).replace(t, new)
        return m.group(0)
    return _TOK.sub(sub, text)
def clean(s): return re.sub(r'\s+', ' ', s).strip().replace('\\', '∖')      # a set difference written with a backslash
rows = {}; stats = collections.Counter()
def add(rel, kind, name, qual, basis, conf, var, desc, base):
    if rel in rows:
        r = rows[rel]
        if r['name'] == name and r['qualified_name'] == qual: stats['same release name, same row (merged)'] += 1; return
        print('DUPLICATE release name:', rel, '|', r['name'], r['basis'], '|', name, basis, base); stats['duplicate'] += 1; return
    rows[rel] = dict(release_name=rel, kind=kind, name=name, qualified_name=qual, basis=basis, confidence=conf, differs_between_projects=var, description=desc)
# ---- 1. the December rows
for r in R:
    base = r['current_qualified_name']; q = N1.rename(base)
    if N0.rename(base) != r['proposed_qualified_name']: stats['December row: namer disagrees with the published qualified name'] += 1
    if q != r['proposed_qualified_name']: stats['December rows with a new qualified name'] += 1
    if q.rpartition('.')[2] != r['proposed_name']: print('December name changed?', base, r['proposed_name'], q); stats['December name changed'] += 1
    d0 = clean(r['reason']); d1 = fix_names(d0)
    if d1 != d0: stats['December descriptions with a name carried to its new form'] += 1
    add(r['original_qualified_name'], r['kind'], r['proposed_name'], q, r['source'], r['confidence'], r.get('variants', ''), d1, base)
    if base in mp.get('third_pre', {}):                # a name of December that the third review found false and replaced
        t3_ = mp['third_pre'][base]
        rows[r['original_qualified_name']].update(name=q.rpartition('.')[2], basis='Third review, renamed', confidence=t3_['confidence'], description=fix_names(clean(t3_['description'])))
        stats['December rows renamed by the third review'] += 1
# ---- 2. the decisions of the review
DEC17 = pickle.load(open(W2 + '/data/map-new.pkl.t10', 'rb'))['dec']
KIND = {'ns': 'namespace', 'field': 'field'}
for base, d in sorted(mp['dec'].items()):
    kind = M[base]['kind'] if base in M and d['kind'] != 'field' else KIND.get(d['kind'], 'def')
    if d['kind'] == 'decl' and base not in M: print('no kind for', base); stats['decl without master entry'] += 1
    rel = d['release']
    if d['kind'] == 'field':
        st, _, w = base.rpartition('.'); rel = orig(st) + '.' + word2code.get(w, w)
        if '<' in rel or w not in word2code: print('field release name?', base, rel)
    elif '<' in rel: print('release name?', base, rel)
    q = N1.rename(base); new = q.rpartition('.')[2]
    if new != d['new']: print('map and decision disagree:', base, d['new'], new); stats['map/decision disagree'] += 1
    kept = d['new'] == d['cur']
    desc = fix_names(clean(mp['reason2'].get(base) or d['why']))
    second = base not in DEC17          # an item of the pass of 18 Dec: a machine-made name that mentions a published result or an identified word
    basis = ('Machine-made name, kept' if kept else 'Machine-made name, renamed') if second else ('Inherited word, kept' if kept else 'Inherited word, renamed')
    if d.get('third'): basis = 'Third review, renamed' if d['third'] == 'rename' else 'Third review, kept'      # decided (again) by the third review
    assert d['conf'] in ('high', 'medium', 'low', 'reviewed'), (base, d['conf'])      # set by merge2.py: the confidence of the reading whose name is published
    add(rel, kind, new, q, basis, d['conf'], variants(base, d['kind']), desc, base)
    stats[('pass of 18 Dec: ' if second else 'review: ') + ('kept' if kept else 'renamed')] += 1
    if not second and DEC17[base]['new'] != d['new']: stats['review: kept on 17 Dec, renamed on the second reading'] += 1
# ---- 3. machine-made words built on a replaced word
DERIVED_READ = mp['derived_read']                # data/derived-overrides.tsv as the merge read it
for base, x in sorted(mp['derived'].items()):
    if base not in mp['pre']: stats['derived name dropped'] += 1; continue
    q = N1.rename(base)
    desc = (f"A machine-made word built on `{x['stem']}`, the former word of the declaration it refers to; that declaration is now "
            f"`{x['follows']}`, and this name follows it. Not read individually.")
    ov = DERIVED_READ.get(x['release_name'])          # a derived name that two readers read (data/derived-overrides.tsv with a basis)
    if ov: stats['derived names read by two readers'] += 1
    add(x['release_name'], M[base]['kind'] if base in M else 'def', q.rpartition('.')[2], q, ov['basis'] if ov else 'Follows a renamed declaration',
        ov['confidence'] if ov else '', variants(base, 'decl'), fix_names(clean(ov['description'])) if ov else desc, base)      # the confidence of the reading (merge2.py checks it against the readers' answers)
    stats['derived'] += 1
# ---- 4. project-12 copies that take the name the declaration has elsewhere
for b12, x in sorted(mp.get('follow12', {}).items()):
    if x['release'] in rows: stats['project-12 copy of a row above'] += 1; continue
    q = N1.rename(x['other'])
    desc = (f"In project 12 the edition gave this declaration the word `{x['word']}`, one of the project's own words (names/scoped.tsv) written for "
            f"another declaration; it now has there the name it has in every other project.")
    add(x['release'], M[x['other']]['kind'] if x['other'] in M else 'def', q.rpartition('.')[2], q, 'Project 12: as in the other projects', '', '', desc, b12)
    stats['project-12 rows'] += 1
cols = ['release_name', 'kind', 'name', 'qualified_name', 'basis', 'confidence', 'differs_between_projects', 'description']
# ---- a qualified name on more than one row: only the cases decided and listed in data/same-name.tsv
byq = collections.defaultdict(set)
for r in rows.values(): byq[(r['qualified_name'], r['kind'] == 'namespace')].add(r['release_name'])
shared = {q: v for (q, _), v in byq.items() if len(v) > 1}
SAME = mp['same']                                # data/same-name.tsv as the merge read it
assert set(shared) == set(SAME), ('qualified names on more than one row', sorted(set(shared) ^ set(SAME)))
for q, r in SAME.items():
    assert shared[q] == set(r['release_names'].split(' | ')), (q, shared[q])
    if r['case'] == 'private copies':
        # Every file of the tree that has this name in it at all is looked at by itself: it must declare the name exactly
        # once, and that declaration must be private. A declaration is recognised with attributes before it, with any
        # modifiers and any white space between the words; and a file that has the name but no declaration that is
        # recognised fails as well, so that a way of writing a declaration that this reading does not know cannot pass
        # for "no declaration here". The file is read as Lean reads it: comments, strings and characters are no code.
        last = q.rpartition('.')[2]
        from shape import code_only, FIRST, REST  # the lexer of shape.py: comments, strings and characters blanked; Lean's identifier characters
        # where the name begins and ends is decided by Lean's identifier characters (`continuousOn_theta₂` is another name)
        word = re.compile(f"(?<!{REST})" + re.escape(last) + f"(?!{REST})")
        # after the name: nothing that continues it; `.{u}`, the universe parameters of a declaration, does not continue it
        decl = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t\n]*)*((?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t\n]+)*)"
                          r"(?:theorem|lemma|def|abbrev|instance|opaque|axiom|structure|class|inductive)[ \t\n]+" + f"(?:{FIRST}{REST}*\\.)*"
                          + re.escape(last) + r"(?:(?=\.\{)|(?!\.|" + REST + "))", re.M)
        copies = 0
        for path_ in sorted(LEAN_FILES):            # the files verified above against the seal: every Lean file of every project
            if True:
                d_, f_ = os.path.split(path_)
                t_ = open(path_, encoding='utf-8').read()
                if last not in t_: continue
                # only what stands in code counts: a declaration in a comment is none. And a name may be written between
                # « and »: with the marks taken away, `theorem «name»` reads as the declaration it is
                t_ = code_only(t_).replace('«', '').replace('»', '')
                if not word.search(t_): continue
                found = [m_.group(1).split() for m_ in decl.finditer(t_)]
                assert len(found) == 1 and 'private' in found[0], (q, os.path.join(d_, f_), 'declarations of the name, with their modifiers:', found)
                copies += 1
        assert copies >= 2, (q, copies)
        print(f'private copies of {q}: {copies} files, each with one private declaration')
        desc = {(x['kind'], x['basis'], x['description']) for x in rows.values() if x['qualified_name'] == q}; assert len(desc) == 1, (q, desc)
print('qualified names on more than one row, all listed in same-name.tsv:', len(shared))
with written(OUT + '/renames.tsv', encoding='utf-8', newline='') as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n', quoting=csv.QUOTE_NONE, escapechar='\\')
    w.writerow(cols)
    for rel in sorted(rows): w.writerow([rows[rel][c] for c in cols])
print('renames.tsv:', len(rows), 'rows'); print(dict(stats))
print('basis:', collections.Counter(r['basis'] for r in rows.values()).most_common())
print('kind:', collections.Counter(r['kind'] for r in rows.values()).most_common())
print('confidence:', collections.Counter(r['confidence'] for r in rows.values()).most_common())
print('names carried in descriptions:', sum(nsub.values()), 'in', len(nsub), 'distinct;', nsub.most_common(12))
bad = [r for r in rows.values() if '\t' in r['description'] or '\\' in r['description']]
print('descriptions with a backslash or tab:', len(bad))
# ---- final-modules.tsv
L = mp['layout']; T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb'))['tab']
with written(OUT + '/final-modules.tsv', encoding='utf-8') as f:
    f.write('release_module\tpath\tprojects\tused_by_all_56_proofs\n')
    for o in sorted(L['path']):
        f.write(f"{o}\t{L['path'][o].replace('.', '/')}.lean\t{len(T[o]['paths'])}\t{'yes' if T[o].get('nviews') == 56 else ''}\n")
# ---- the records of replacements: one archive for each of the 15 projects, or none is copied
srcs = {p: f'{W2}/data/occ/{TAG}/{p}.jsonl.gz' for p in PD}
lacking = [p for p, s in srcs.items() if os.path.islink(s) or not os.path.isfile(s)]
if lacking or len(srcs) != 15: sys.exit(f'refused: {len(srcs)} projects, and no record archive for {lacking}: nothing was copied to names/occurrences/')
if os.path.islink(OUT + '/occurrences'): sys.exit('refused: names/occurrences is a symbolic link')
os.makedirs(OUT + '/occurrences', exist_ok=True); n = 0
for p, s in srcs.items():
    with written(f'{OUT}/occurrences/{p}.jsonl.gz', 'wb') as f: f.write(open(s, 'rb').read())
    n += 1
print('final-modules.tsv:', len(L['path']), 'modules | occurrence records copied:', n)
