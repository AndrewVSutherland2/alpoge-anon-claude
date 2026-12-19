#!/usr/bin/env python3
"""Guesses withdrawn in files that no proof file imports. Lean recorded nothing for those files, so the renaming cannot
see which declaration an identifier in them refers to: where a word sits on several declarations it guesses, and a
guess can name the wrong one (`R.logHeightLeFinrank_2` written `R.powAddTwo`, the new name of another declaration that
had the same word), or take a declaration for a local name. The list is rename2/data/unbuilt-guesses.tsv (project,
base_module, line, old, wrong, right, found), found by compiling those files against the built projects: on the given
line of the base text the identifier `old` was written `wrong`; the declaration it refers to is now called `right`
(equal to `old` where that declaration kept its word). Each recorded replacement of that line that turns `old` into
`wrong` is rewritten to give `right`, or dropped where the text then stays as it was, in the records
(rename2/data/occ), and the files of trees/<tag> are rewritten from their base text.
usage: patch_unbuilt_guess.py <tag>      (once, after patch_unbuilt_decl.py)"""
import gzip, json, os, sys, io, tempfile, re
W2 = '/home/claude/grh/levent/rename2'; REPO = '/home/claude/alpoge-lean-readable'; BASE = '/home/claude/grh/levent/rename/base/projects'
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tagdirs import checked_tag, record_archive, changing
from stage import table
if len(sys.argv) != 2: sys.exit('usage: ' + os.path.basename(__file__) + ' <tag>')
TAG = checked_tag(sys.argv[1], records=True, exclusive=True)      # this step writes the tree and the records: no other step reads them meanwhile

def write_lean(path, text):
    """Replace a Lean file of the regenerated tree: nothing from trees/ down to the file may be a symbolic link, the file
    must be there as a regular file, and the new text is written beside it and moved into place."""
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
FIX = table(W2 + '/data/unbuilt-guesses.tsv', ['project', 'base_module', 'line', 'old', 'wrong', 'right', 'found'])
NAME = r"[^\W\d][\w'!?]*"
def word(w):
    """w as one whole component of an identifier: not inside a longer word (Lean's identifier characters)"""
    assert re.fullmatch(NAME, w), w
    return re.compile(r"(?<![\w'!?])" + re.escape(w) + r"(?![\w'!?])")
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
seen = set()
for f in FIX:
    k = (f['project'], f['base_module'], f['line'], f['old'])
    if k in seen: sys.exit(f'refused: two rows for {k}')
    seen.add(k)
    if f['wrong'] == f['right'] or f['old'] == f['wrong']: sys.exit(f'refused: a row that changes nothing: {k}')
# From the first replacement to the last the tree is not marked complete (tagdirs.changing): a file of the tree is
# replaced before the archive of its project, and a step that stops in between must not leave a tree that can be sealed
# with records that do not belong to it.
with changing(TAG):
    for proj in sorted({f['project'] for f in FIX}):
        op = record_archive(TAG, proj)                        # the records of this tag's run: a regular file in the tag's own directory
        recs = [json.loads(l) for l in gzip.open(op, 'rt', encoding='utf-8')]
        touched = {}
        for fx in [f for f in FIX if f['project'] == proj]:
            mod, ln, old, wrong, right = fx['base_module'], int(fx['line']), fx['old'], fx['wrong'], fx['right']
            r = next((x for x in recs if x[0] == mod), None)
            assert r is not None, mod
            base = open(f'{BASE}/{PD[proj]}/src/{mod.replace(".", "/")}.lean', encoding='utf-8', newline='').read()
            line = base.split('\n')[ln - 1]; v = r[2].get(str(ln - 1))
            assert v is not None, (proj, mod, ln, 'no replacement is recorded on this line')
            po, pw = word(old), word(wrong); tr = []; hit = 0
            for j in range(1, len(v), 3):
                a, n, new = v[j], v[j + 1], v[j + 2]; span = line[a:a + n]
                if po.search(span) and pw.search(new):
                    # the replaced text holds `old` once, what replaced it holds `wrong` once, and outside that word the
                    # two agree with what the renaming of the other components gave
                    assert len(po.findall(span)) == 1 and len(pw.findall(new)) == 1, (mod, ln, span, new)
                    new2 = pw.sub(lambda m: right, new); hit += 1
                    if new2 == span: continue                      # the text stays as it was: no replacement here
                    new = new2
                tr.append((a, n, new))
            assert hit, (proj, mod, ln, old, wrong, line[:140])
            if tr or v[0]: r[2][str(ln - 1)] = [v[0]] + [x for t in tr for x in t]
            else: del r[2][str(ln - 1)]
            touched[mod] = r
            print(f'{proj} {r[1]}:{ln}: {hit} x {old}: {wrong} -> {right}')
        for mod, r in touched.items():
            base = open(f'{BASE}/{PD[proj]}/src/{mod.replace(".", "/")}.lean', encoding='utf-8', newline='').read()
            path = f'{W2}/trees/{TAG}/{proj}/{r[1].replace(".", "/")}.lean'
            before = open(path, encoding='utf-8', newline='').read(); after = apply(base, r[2])
            nb, na = before.split('\n'), after.split('\n')
            d = [i + 1 for i, (x, y) in enumerate(zip(nb, na)) if x != y]
            want = sorted({int(f['line']) for f in FIX if f['project'] == proj and f['base_module'] == mod})
            assert len(nb) == len(na) and d == want, (mod, d, want)
            # on those lines the wrong word is gone and nothing but that word changed
            for i in d:
                rows = [f for f in FIX if f['project'] == proj and f['base_module'] == mod and int(f['line']) == i]
                x = nb[i - 1]
                for f in rows: x = word(f['wrong']).sub(lambda m, f=f: f['right'], x)
                assert x == na[i - 1], (mod, i, nb[i - 1][:160], na[i - 1][:160])
            write_lean(path, after)
        # written beside and moved into place; no time stamp and no file name in the archive, so that its bytes depend on the records only
        fd, tmp = tempfile.mkstemp(prefix='.' + os.path.basename(op) + '.', dir=os.path.dirname(op)); os.close(fd); os.chmod(tmp, 0o644)
        with open(tmp, 'wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz, io.TextIOWrapper(gz, encoding='utf-8') as f:
            for r in recs: f.write(json.dumps(r, ensure_ascii=False, separators=(',', ':')) + '\n')
        os.replace(tmp, op)
print(f'{len(FIX)} line(s) corrected in files no proof imports')
