#!/usr/bin/env python3
"""Corrections, in files that no proof file imports (Lean recorded no references for them), of references the renaming
misses: a qualified name whose namespace was renamed, pointing at a declaration that itself lives in such a file.
The list is rename2/data/unbuilt-fixes.tsv (found by compiling those files against the built projects). Each
correction is added to the recorded replacements (rename2/data/occ) and the file of trees/<tag> is rewritten from its
base text.   usage: patch_unbuilt2.py <tag>"""
import gzip, json, os, sys, csv, io, tempfile
W2 = '/home/claude/grh/levent/rename2'; REPO = '/home/claude/alpoge-lean-readable'; BASE = '/home/claude/grh/levent/rename/base/projects'
TAG = sys.argv[1]
PD = dict(l.rstrip('\n').split('\t') for l in open(REPO + '/tools/projects.tsv'))
FIX = list(csv.DictReader(open(W2 + '/data/unbuilt-fixes.tsv', encoding='utf-8', newline=''), delimiter='\t'))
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
    for fx in [f for f in FIX if f['project'] == proj]:
        mod, ln, old, new = fx['base_module'], int(fx['line']), fx['old'], fx['new']
        r = next((x for x in recs if x[0] == mod), None)
        if r is None: r = [mod, mod, {}]; recs.append(r)
        base = open(f'{BASE}/{PD[proj]}/src/{mod.replace(".", "/")}.lean', encoding='utf-8', newline='').read()
        line = base.split('\n')[ln - 1]; v = r[2].setdefault(str(ln - 1), [0])
        covered = [(v[j], v[j] + v[j + 1]) for j in range(1, len(v), 3)]; add = []; p = 0
        while True:
            a = line.find(old + '.', p)
            if a < 0: break
            p = a + 1
            if a > 0 and (line[a - 1].isalnum() or line[a - 1] in '_.'): continue
            if any(x <= a < y for x, y in covered): continue
            add.append((a, len(old), new))
        path = f'{W2}/trees/{TAG}/{proj}/{r[1].replace(".", "/")}.lean'
        if not add:
            print(f'{proj} {r[1]}:{ln}: nothing to add for {old}. (already covered)'); continue
        tr = sorted([(v[j], v[j + 1], v[j + 2]) for j in range(1, len(v), 3)] + add)
        r[2][str(ln - 1)] = [v[0]] + [x for t in tr for x in t]
        r[2] = {k: r[2][k] for k in sorted(r[2], key=int)}
        before = open(path, encoding='utf-8', newline='').read(); after = apply(base, r[2])
        d = [(i + 1, x, y) for i, (x, y) in enumerate(zip(before.split('\n'), after.split('\n'))) if x != y]
        assert len(d) == 1 and d[0][0] == ln and len(before.split('\n')) == len(after.split('\n')), d
        print(f'{proj} {r[1]}:{ln}: {len(add)} reference(s) {old}. -> {new}.')
        open(path, 'w', encoding='utf-8', newline='').write(after)
    # written beside and moved into place; no time stamp and no file name in the archive, so that its bytes depend on the records only
    fd, tmp = tempfile.mkstemp(prefix='.' + os.path.basename(op) + '.', dir=os.path.dirname(op)); os.close(fd); os.chmod(tmp, 0o644)
    with open(tmp, 'wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz, io.TextIOWrapper(gz, encoding='utf-8') as f:
        for r in recs: f.write(json.dumps(r, ensure_ascii=False, separators=(',', ':')) + '\n')
    os.replace(tmp, op)
