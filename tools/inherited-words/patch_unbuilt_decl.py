#!/usr/bin/env python3
"""Names of declarations that are declared in files no proof file imports (Lean recorded nothing for those files, so
the renaming does not see them): the replacements of rename2/data/unbuilt-renames.tsv (project, base_module, line, old,
new, found) are applied as whole identifier words on the given lines, added to the recorded replacements
(rename2/data/occ) and the files of trees/<tag> are rewritten from their base text.   usage: patch_unbuilt_decl.py <tag>"""
import gzip, json, os, sys, csv, io, tempfile, re
W2 = '/home/claude/grh/levent/rename2'; REPO = '/home/claude/alpoge-lean-readable'; BASE = '/home/claude/grh/levent/rename/base/projects'
TAG = sys.argv[1]
PD = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv'))
FIX = list(csv.DictReader(open(W2 + '/data/unbuilt-renames.tsv', encoding='utf-8', newline=''), delimiter='\t'))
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
for proj in sorted({f['project'] for f in FIX}):
    op = f'{W2}/data/occ/{proj}.jsonl.gz'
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
        open(path, 'w', encoding='utf-8', newline='').write(after)
    # written beside and moved into place; no time stamp and no file name in the archive, so that its bytes depend on the records only
    fd, tmp = tempfile.mkstemp(prefix='.' + os.path.basename(op) + '.', dir=os.path.dirname(op)); os.close(fd); os.chmod(tmp, 0o644)
    with open(tmp, 'wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz, io.TextIOWrapper(gz, encoding='utf-8') as f:
        for r in recs: f.write(json.dumps(r, ensure_ascii=False, separators=(',', ':')) + '\n')
    os.replace(tmp, op)
