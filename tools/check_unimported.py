#!/usr/bin/env python3
"""Check names/unimported-files.tsv against the import graph of projects/, without building anything.

A proof file is a file `src/Statements/*Proved*.lean` of a project. The table lists every Lean file under a
project's `src/` that no proof file of that project imports, directly or through other files of the project (the
proof files themselves are not listed). This program reads the `import` lines of every Lean file, recomputes that
list, and compares it with the table row for row. It also checks that there are 56 proof files and that every
import of a project's own module resolves to a file. With --write it writes the table instead of comparing.

usage: check_unimported.py <repository root> [--write]"""
import sys, os, re

IMPORT = re.compile(r'^(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?(\S+)\s*$')


def imports(text):
    """The modules imported by a Lean file: the import lines of its header (comments and `module` may precede)."""
    out = []; depth = 0
    for line in text.split('\n'):
        s = line.strip()
        if depth:                                   # inside a block comment
            depth += s.count('/-') - s.count('-/')
            continue
        if not s or s.startswith('--') or s in ('module', 'prelude'): continue
        if s.startswith('/-'):
            depth = s.count('/-') - s.count('-/')
            continue
        m = IMPORT.match(s)
        if not m: break                             # the header has ended
        out.append(m.group(1))
    return out


def unimported(files):
    """files: {path relative to src/, with '/': text}. Returns (proof files, unimported files, unresolved imports)."""
    mod = {p[:-5].replace('/', '.'): p for p in files}
    roots = {p.split('/')[0].removesuffix('.lean') for p in files}        # P, Q, R, Statements, Main, ...
    proofs = sorted(p for p in files if p.startswith('Statements/') and 'Proved' in p.rpartition('/')[2])
    seen = set(proofs); todo = list(proofs); unresolved = []
    while todo:
        p = todo.pop()
        for m in imports(files[p]):
            q = mod.get(m)
            if q is None:
                if m.split('.')[0] in roots: unresolved.append((p, m))
                continue                                                    # Mathlib, Lean, ...
            if q not in seen: seen.add(q); todo.append(q)
    return proofs, sorted(set(files) - seen), unresolved


def read_project(src):
    files = {}
    for d, _, fs in os.walk(src):
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(d, f)
                files[os.path.relpath(p, src).replace(os.sep, '/')] = open(p, encoding='utf-8').read()
    return files


def main():
    repo = sys.argv[1]; write = '--write' in sys.argv[2:]
    table = os.path.join(repo, 'names', 'unimported-files.tsv')
    rows = []; nproof = nfiles = 0; bad = []
    for proj in sorted(os.listdir(os.path.join(repo, 'projects'))):
        src = os.path.join(repo, 'projects', proj, 'src')
        if not os.path.isdir(src): continue
        files = read_project(src); nfiles += len(files)
        proofs, un, unresolved = unimported(files)
        nproof += len(proofs); bad += [(proj,) + u for u in unresolved]
        rows += [(proj, 'src/' + p) for p in un]
    rows.sort()
    print(f'Lean files: {nfiles} | proof files: {nproof} | files that no proof file imports: {len(rows)}')
    ok = True
    if nproof != 56: print('PROBLEM: expected 56 proof files'); ok = False
    for b in bad[:20]: print('PROBLEM: import does not resolve:', *b)
    ok = ok and not bad
    if write:
        with open(table, 'w', encoding='utf-8', newline='') as f:
            f.write('project\tfile\n' + ''.join(f'{a}\t{b}\n' for a, b in rows))
        print('written:', table)
    else:
        listed = [tuple(l.rstrip('\n').split('\t')) for l in list(open(table, encoding='utf-8'))[1:]]
        exist = sum(os.path.isfile(os.path.join(repo, 'projects', a, b)) for a, b in listed)
        print(f'the table lists {len(listed)} files, of which {exist} exist')
        missing = sorted(set(rows) - set(listed)); extra = sorted(set(listed) - set(rows))
        for r in missing[:20]: print('PROBLEM: not imported by a proof file, but not in the table:', *r)
        for r in extra[:20]: print('PROBLEM: in the table, but imported by a proof file or absent:', *r)
        same = listed == rows
        if not missing and not extra and not same: print('PROBLEM: the table has the right files in another order or twice')
        print(f'table equal to the computed list: {"yes" if same else "NO"} ({len(set(rows) & set(listed))} of {len(rows)})')
        ok = ok and same and exist == len(listed)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
