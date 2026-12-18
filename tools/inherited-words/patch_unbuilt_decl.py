#!/usr/bin/env python3
"""Names of declarations that are declared in files no proof file imports (Lean recorded nothing for those files, so
the renaming does not see them): the replacements of rename2/data/unbuilt-renames.tsv (project, base_module, line, old,
new, found) are applied as whole identifier words on the given lines, added to the recorded replacements
(rename2/data/occ) and the files of trees/<tag> are rewritten from their base text.   usage: patch_unbuilt_decl.py <tag>"""
import gzip, json, os, sys, csv, io, tempfile, re
W2 = '/home/claude/grh/levent/rename2'; REPO = '/home/claude/alpoge-lean-readable'; BASE = '/home/claude/grh/levent/rename/base/projects'
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tagdirs import checked_tag, record_archive, changing
from stage import table
if len(sys.argv) != 2: sys.exit('usage: ' + os.path.basename(__file__) + ' <tag>')
# before anything is opened: the tag is a plain name, and its tree and its records are real directories of this tag,
# marked whole by regen.sh --record
TAG = checked_tag(sys.argv[1], records=True, exclusive=True)      # this step writes the tree and the records: no other step reads them meanwhile

def write_lean(path, text):
    """Replace a Lean file of the regenerated tree. The tag is a plain name, nothing from trees/ down to the file may be
    a symbolic link, the file must be there as a regular file, and the new text is written beside it and moved into
    place: a link to a file of another tree is refused, not written through."""
    import re, tempfile
    if not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_-]*', TAG): sys.exit('refused: the tag must be letters, digits, - or _, and not begin with -')
    top = os.path.join(W2, 'trees'); p = os.path.abspath(path); rel = os.path.relpath(p, top)
    if rel.startswith('..') or rel.split(os.sep)[0] != TAG: sys.exit(f'refused: {p} is not in trees/{TAG}')
    cur = top
    for part in [None] + rel.split(os.sep):
        if part is not None: cur = os.path.join(cur, part)
        if os.path.islink(cur): sys.exit(f'refused: {cur} is a symbolic link')
    if not os.path.isfile(p): sys.exit(f'refused: {p} is not a regular file')
    fd, tmp = tempfile.mkstemp(prefix='.' + os.path.basename(p) + '.', dir=os.path.dirname(p))
    with os.fdopen(fd, 'w', encoding='utf-8', newline='') as f: f.write(text)
    os.chmod(tmp, 0o644); os.replace(tmp, p)
PD = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv'))
FIX = table(W2 + '/data/unbuilt-renames.tsv', ['project', 'base_module', 'line', 'old', 'new', 'found'])
ID = "A-Za-z0-9_'"
def apply(text, rec):
    lines = text.split('\n')
    for k, v in rec.items():
        i = int(k); line = lines[i]; out = []; p = 0
        for j in range(1, len(v), 3):
            a, n, new = v[j], v[j + 1], v[j + 2]
            out.append(line[p:a]); out.append(new); p = a + n
        out.append(line[p:]); line = ''.join(out); sh = v[0]
        lines[i] = ' ' * sh + line if sh > 0 else line[-sh:] if sh < 0 else line
    return '\n'.join(lines)
# From the first replacement to the last the tree is not marked complete (tagdirs.changing): a file of the tree is
# replaced before the archive of its project, and a step that stops in between must not leave a tree that can be sealed
# with records that do not belong to it.
with changing(TAG):
    for proj in sorted({f['project'] for f in FIX}):
        op = record_archive(TAG, proj)                        # the records of this tag's run: a regular file in the tag's own directory
        recs = [json.loads(l) for l in gzip.open(op, 'rt', encoding='utf-8')]
        touched = {}
        for fx in [f for f in FIX if f['project'] == proj]:
            mod, ln, old, new = fx['base_module'], int(fx['line']), fx['old'], fx['new']
            r = next((x for x in recs if x[0] == mod), None)
            assert r is not None, mod
            base = open(f'{BASE}/{PD[proj]}/src/{mod.replace(".", "/")}.lean', encoding='utf-8', newline='').read()
            line = base.split('\n')[ln - 1]; v = r[2].setdefault(str(ln - 1), [0])
            covered = [(v[j], v[j] + v[j + 1]) for j in range(1, len(v), 3)]
            pat = re.compile(f"(?<![{ID}])" + re.escape(old) + f"(?![{ID}])")
            add = [(m.start(), len(old), new) for m in pat.finditer(line) if not any(x <= m.start() < y for x, y in covered)]
            # an occurrence inside a recorded replacement (a qualified name whose namespace was renamed): rewrite it there
            inside = 0
            for j in range(1, len(v), 3):
                if any(v[j] <= m.start() < v[j] + v[j + 1] for m in pat.finditer(line)):
                    assert len(pat.findall(v[j + 2])) == 1, (mod, ln, v[j + 2]); v[j + 2] = pat.sub(new, v[j + 2]); inside += 1
            assert add or inside, (proj, mod, ln, old, line[:120])
            tr = sorted([(v[j], v[j + 1], v[j + 2]) for j in range(1, len(v), 3)] + add)
            assert all(tr[i][0] + tr[i][1] <= tr[i + 1][0] for i in range(len(tr) - 1)), (mod, ln, tr)
            r[2][str(ln - 1)] = [v[0]] + [x for t in tr for x in t]
            r[2] = {k: r[2][k] for k in sorted(r[2], key=int)}
            touched[mod] = r
            print(f'{proj} {r[1]}:{ln}: {len(add) + inside} x {old} -> {new}')
        for mod, r in touched.items():
            base = open(f'{BASE}/{PD[proj]}/src/{mod.replace(".", "/")}.lean', encoding='utf-8', newline='').read()
            path = f'{W2}/trees/{TAG}/{proj}/{r[1].replace(".", "/")}.lean'
            before = open(path, encoding='utf-8', newline='').read(); after = apply(base, r[2])
            nb, na = before.split('\n'), after.split('\n')
            d = [i + 1 for i, (x, y) in enumerate(zip(nb, na)) if x != y]
            want = sorted({int(f['line']) for f in FIX if f['project'] == proj and f['base_module'] == mod})
            assert len(nb) == len(na) and d == want, (mod, d, want)
            write_lean(path, after)
        # written beside and moved into place; no time stamp and no file name in the archive, so that its bytes depend on the records only
        fd, tmp = tempfile.mkstemp(prefix='.' + os.path.basename(op) + '.', dir=os.path.dirname(op)); os.close(fd); os.chmod(tmp, 0o644)
        with open(tmp, 'wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz, io.TextIOWrapper(gz, encoding='utf-8') as f:
            for r in recs: f.write(json.dumps(r, ensure_ascii=False, separators=(',', ':')) + '\n')
        os.replace(tmp, op)
