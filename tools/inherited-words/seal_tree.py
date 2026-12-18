"""Seal a regenerated tree, or verify the seal: trees/<tag>/.manifest lists every file of the tree with its sha256.

Sealing (after regen.sh and the patches, before apply_tree.sh) first checks the tree against what it was made from:
regen.sh marked it complete, and for each of the 15 projects the Lean files are exactly the modules of the tree
before the final renaming, each at the place the map gives it, no more and no fewer. The map is the one the tree was
regenerated with, trees/<tag>/.map.pkl (regen.sh copies it there before the first project), never data/map-new.pkl.
Then it writes the manifest, in which it also records the hash of that map, so that the name tables are written from
the map of this tree, and the hash of each project's record archive (data/occ/<tag>/, written by a
run with --record and extended by the patch steps), so that the records copied into the repository are those of this
tree. Verifying (--verify, which apply_tree.sh runs before it copies anything) checks that the tree still has
exactly the files of the manifest, each with its hash, and that tools/projects.tsv, which says where each project
goes and whose hash the manifest records too, is still the table of the sealing: a file removed, added or changed
since sealing is reported, a table changed since then as well,
and the copy, which removes from the repository what the tree does not have, does not run. A tree with a symbolic
link, or with anything that is not a regular file in a real directory, is refused both when sealing and when verifying.
usage: seal_tree.py <tag> [--verify]"""
import sys, os, glob, hashlib, pickle, tempfile
sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
import re
W2 = '/home/claude/grh/levent/rename2'; TAG = sys.argv[1]; OPTS = sys.argv[2:]; verify = '--verify' in OPTS
if any(o not in ('--verify', '--print-table-hash') for o in OPTS): sys.exit('usage: seal_tree.py <tag> [--verify [--print-table-hash]]')
root = f'{W2}/trees/{TAG}'; man = root + '/.manifest'; MAP = root + '/.map.pkl'
def fail(*a): print('REFUSED:', *a, file=sys.stderr); sys.exit(1)
def map_bytes():
    if os.path.islink(MAP) or not os.path.isfile(MAP): fail(f'trees/{TAG} has no map of its own (.map.pkl, which regen.sh {TAG} writes)')
    return open(MAP, 'rb').read()
def map_hash(): return hashlib.sha256(map_bytes()).hexdigest()
# the tag names a real directory directly under trees/, and the tree's own two files are regular files: a symbolic link
# at the manifest would be followed when it is written, and one at the tree would seal or verify some other tree
if not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_-]*', TAG): fail('the tag must be letters, digits, - or _, and not begin with -')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tagdirs import lock_tag
lock_tag(TAG, exclusive=not verify)              # sealing writes the manifest; verifying reads: held until this program ends
for p in (W2 + '/trees', root):
    if os.path.islink(p) or not os.path.isdir(p): fail(p, 'is missing or is a symbolic link')
if os.path.realpath(root) != os.path.join(os.path.realpath(W2 + '/trees'), TAG): fail(f'trees/{TAG} does not resolve to a directory directly under trees/')
for p in (root + '/.complete', man):
    if os.path.islink(p) or (os.path.lexists(p) and not os.path.isfile(p)): fail(p, 'is a symbolic link or not a regular file')
def _stop(e): raise e                               # a directory that cannot be listed stops the program: it is not skipped
def lean_files(top):
    """The Lean files below top, relative to it; any error while listing a directory is raised."""
    out = set()
    if os.path.islink(top) or not os.path.isdir(top): fail(top, 'is missing or is a symbolic link')
    for d, ds, fs in os.walk(top, onerror=_stop):
        for x in ds + fs:                           # a linked directory would be passed over, and with it its modules
            if os.path.islink(os.path.join(d, x)): fail('a symbolic link in a tree that is read:', os.path.join(d, x))
        out |= {os.path.relpath(os.path.join(d, f), top) for f in fs if f.endswith('.lean')}
    # a module is its path with dots below: a name with a dot of its own (P.A.lean beside P/A.lean) would be the same module
    dotted = [p for p in out if any('.' in c for c in p[:-5].split(os.sep))]
    if dotted: fail('a file or directory name has a dot in it:', os.path.join(top, sorted(dotted)[0]))
    return out
def listing():
    """Every file of the tree with its hash. A symbolic link or anything that is not a regular file or a directory is
    refused, here as in sealing: the copy would carry a link over as a link, whatever it points to today."""
    out = {}
    for pr in PD:
        top = f'{root}/{pr}'
        if os.path.islink(top) or not os.path.isdir(top): fail(f'trees/{TAG}/{pr} is missing or is a symbolic link')
        for d, ds, fs in os.walk(top, onerror=_stop):
            for x in ds:
                if os.path.islink(os.path.join(d, x)): fail('a symbolic link in the tree:', os.path.relpath(os.path.join(d, x), root))
            for f in fs:
                p = os.path.join(d, f)
                if os.path.islink(p) or not os.path.isfile(p): fail('not a regular file:', os.path.relpath(p, root))
                out[os.path.relpath(p, root)] = hashlib.sha256(open(p, 'rb').read()).hexdigest()
    return out
if not os.path.isfile(root + '/.complete'): fail(f'trees/{TAG} is not marked complete by regen.sh')
TABLE = REPO + '/tools/projects.tsv'                  # the table common.py read PD from: which directory each project is
def table_hash(): return hashlib.sha256(open(TABLE, 'rb').read()).hexdigest()
if verify:
    if not os.path.isfile(man): fail(f'trees/{TAG} has no manifest (seal_tree.py {TAG})')
    want = dict(l.rstrip('\n').split('  ', 1)[::-1] for l in open(man, encoding='utf-8'))
    sealed_table = want.pop('@tools/projects.tsv', None)
    sealed_map = want.pop('@map', None)
    if sealed_map is None: fail(f'the manifest of trees/{TAG} does not record the map (seal it again)')
    if sealed_map != map_hash(): fail(f'trees/{TAG}/.map.pkl is not the map that was sealed with the tree')
    for k in [k for k in want if k.startswith('@occ/')]:      # the records of the run, if it was recorded: sealed with the tree
        q = f'{W2}/data/occ/{TAG}/{k[5:]}'; h = want.pop(k)
        if os.path.islink(q) or not os.path.isfile(q) or hashlib.sha256(open(q, 'rb').read()).hexdigest() != h:
            fail(f'the record archive data/occ/{TAG}/{k[5:]} is not the one that was sealed with the tree')
    if sealed_table is None: fail(f'the manifest of trees/{TAG} does not record the table of projects (seal it again)')
    if sealed_table != table_hash(): fail('tools/projects.tsv is not the table the tree was sealed with')
    have = listing()
    gone = sorted(set(want) - set(have)); new = sorted(set(have) - set(want)); changed = sorted(p for p in set(want) & set(have) if want[p] != have[p])
    if gone or new or changed or len(want) == 0:
        fail(f'trees/{TAG} is not the tree that was sealed: {len(gone)} files missing, {len(new)} added, {len(changed)} changed', (gone + new + changed)[:3])
    # the hash of the sealed table is printed only after the whole tree has been verified
    print(sealed_table if '--print-table-hash' in OPTS else f'trees/{TAG}: {len(have)} files, as sealed')
else:
    raw = map_bytes(); sealing_map = hashlib.sha256(raw).hexdigest(); themap = pickle.loads(raw)      # read once: what is hashed is what is used
    if 'layout' not in themap: fail(f'trees/{TAG}/.map.pkl is not a whole map (remap.sh did not finish it)')
    modmap = themap['modmap']; total = 0
    for pr in PD:
        src = f'{WORK}/base/projects/{PD[pr]}/src'
        base = {f[:-5].replace('/', '.') for f in lean_files(src)}
        want = {modmap.get(pr, {}).get(m, m).replace('.', '/') + '.lean' for m in base}
        have = lean_files(f'{root}/{pr}')
        if not base or len(want) != len(base): fail(pr, 'the tree before the final renaming has', len(base), 'modules and the map sends them to', len(want), 'files')
        if have != want: fail(pr, f'{len(want - have)} files are missing and {len(have - want)} are not expected', sorted(want ^ have)[:3])
        total += len(have)
    L = listing()
    if len(L) != total: fail('the tree holds', len(L) - total, 'files that are not Lean files')
    fd, tmp = tempfile.mkstemp(prefix='.manifest.', dir=root)     # a new regular file of its own, then moved into place in one step
    with os.fdopen(fd, 'w', encoding='utf-8') as f:
        f.write(f'{table_hash()}  @tools/projects.tsv\n')         # the table of projects is sealed with the tree
        if map_hash() != sealing_map: fail('the map changed while the tree was being sealed')
        f.write(f'{sealing_map}  @map\n')                          # and the map the tree was regenerated with
        occ = f'{W2}/data/occ/{TAG}'                             # and, if the run was recorded, its records of replacements
        if os.path.lexists(occ + '/.recorded'):
            for p_ in (occ, occ + '/.recorded'):
                if os.path.islink(p_): fail(p_, 'is a symbolic link')
            for pr in PD:
                q = f'{occ}/{pr}.jsonl.gz'
                if os.path.islink(q) or not os.path.isfile(q): fail('no record archive', q)
                f.write(f"{hashlib.sha256(open(q, 'rb').read()).hexdigest()}  @occ/{pr}.jsonl.gz\n")
        for p in sorted(L): f.write(f'{L[p]}  {p}\n')
    os.chmod(tmp, 0o644); os.replace(tmp, man)
    print(f'sealed trees/{TAG}: {total} Lean files in {len(PD)} projects, each a module of the tree before the final renaming at its place')
