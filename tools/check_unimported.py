#!/usr/bin/env python3
"""Check names/unimported-files.tsv against the import graph of projects/, without building anything.

A proof file is a file `src/Statements/*Proved*.lean` of a project. The table lists every Lean file under a
project's `src/` that no proof file of that project imports, directly or through other files of the project (the
proof files themselves are not listed). This program reads the imports in the header of every Lean file, recomputes
that list, and compares it with the table row for row. It also checks that there are 56 proof files and that every
import of a project's own module, in every file whether a proof file reaches it or not, resolves to a file. With
--write it writes the table instead of comparing. Before anything else it runs the parser of headers and the
traversal on fixed examples (selftest below) and stops if one fails.

usage: check_unimported.py <repository root> [--write]"""
import sys, os, re

NAME = r"(?:«[^»\n]*»|[^\W\d][\w'!?]*)(?:\.(?:«[^»\n]*»|[^\W\d][\w'!?]*))*"
WORD = re.compile(r"[^\W\d][\w'!?]*")
MODULE = re.compile(NAME)
MODIFIERS = ('public', 'meta', 'private')


def skip(text, i):
    """The position after white space and comments (`-- ...` to the end of the line, nested `/- ... -/`) from i on."""
    n = len(text)
    while i < n:
        if text[i].isspace(): i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i); i = n if j < 0 else j + 1
        elif text.startswith('/-', i):
            depth = 1; i += 2
            while i < n and depth:
                if text.startswith('/-', i): depth += 1; i += 2
                elif text.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
        else: break
    return i


def imports(text):
    """The modules imported by a Lean file. The header is read token by token, as Lean reads it: comments may stand
    anywhere, also after an import on its line or inside one; `module` and `prelude` may precede the imports; an
    import may carry `public`, `meta`, `private` and `all`; the header ends at the first token that begins no import."""
    def word(i):
        m = WORD.match(text, i)
        return (m.group(0), skip(text, m.end())) if m else (None, i)
    out = []; i = skip(text, 0)
    for kw in ('module', 'prelude'):
        w, j = word(i)
        if w == kw: i = j
    while True:
        w, j = word(i)
        while w in MODIFIERS: w, j = word(j)
        if w != 'import': return out
        m = MODULE.match(text, j)
        if m and m.group(0) == 'all':               # `import all M`, unless `all` is itself the module
            k = skip(text, m.end()); m2 = MODULE.match(text, k)
            if m2 and m2.group(0) not in MODIFIERS + ('import',): m = m2
        if not m: return out
        out.append(m.group(0)); i = skip(text, m.end())


def unimported(files):
    """files: {path relative to src/, with '/': text}. Returns (proof files, unimported files, unresolved imports).
    The imports of every file are read and resolved first; the traversal from the proof files comes after."""
    mod = {p[:-5].replace('/', '.'): p for p in files}
    roots = {p.split('/')[0].removesuffix('.lean') for p in files}        # P, Q, R, Statements, Main, ...
    graph = {}; unresolved = []
    for p in sorted(files):
        graph[p] = []
        for m in imports(files[p]):
            if m in mod: graph[p].append(mod[m])
            elif m.split('.')[0] in roots: unresolved.append((p, m))    # anything else is Mathlib, Lean, ...
    proofs = sorted(p for p in files if p.startswith('Statements/') and 'Proved' in p.rpartition('/')[2])
    seen = set(proofs); todo = list(proofs)
    while todo:
        for q in graph[todo.pop()]:
            if q not in seen: seen.add(q); todo.append(q)
    return proofs, sorted(set(files) - seen), unresolved


def selftest():
    """Fixed examples for the header parser and the traversal; an AssertionError stops the program."""
    cases = [
        ('import P.A\nimport P.B\n\ntheorem t : True := trivial\n', ['P.A', 'P.B']),
        ('import P.A -- a comment\nimport P.B\n', ['P.A', 'P.B']),                    # a comment after an import
        ('import P.A /- one -/ import P.B -- two\nimport P.C\n', ['P.A', 'P.B', 'P.C']),
        ('/- Copyright /- nested -/ import P.No -/\n-- import P.No\nimport P.A\n', ['P.A']),
        ('module\n\npublic import P.A\npublic meta import P.B\nimport all P.C\nmeta import P.D\n', ['P.A', 'P.B', 'P.C', 'P.D']),
        ('prelude\nimport Init.Core\n', ['Init.Core']),
        ('import P.A\nopen Foo\nimport P.No\n', ['P.A']),                             # the header has ended
        ("import P.«a b».C'\n/-! import P.No -/\n", ["P.«a b».C'"]),
        ('import /- inside -/ P.A\npublic /- c -/ import -- d\n  P.B\n', ['P.A', 'P.B']),
        ('import all\nimport P.B\n', ['all', 'P.B']),
        ('importFoo P.No\n', []),
        ('theorem t : True := trivial\n', []),
        ('', []),
    ]
    for text, want in cases:
        got = imports(text); assert got == want, (text, got, want)
    files = {'Statements/X.lean': '', 'Statements/XProved.lean': 'import Statements.X\nimport P.A -- used\nimport Mathlib\n',
             'P/A.lean': 'import P.C', 'P/B.lean': 'import P.Missing\nimport P.A', 'P/C.lean': '',
             'Main.lean': 'import Statements.XProved'}
    proofs, un, bad = unimported(files)
    assert proofs == ['Statements/XProved.lean'] and un == ['Main.lean', 'P/B.lean'], (proofs, un)
    assert bad == [('P/B.lean', 'P.Missing')], bad      # an unresolved import in a file that no proof file imports


def read_project(src):
    files = {}
    for d, _, fs in os.walk(src):
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(d, f)
                files[os.path.relpath(p, src).replace(os.sep, '/')] = open(p, encoding='utf-8').read()
    return files


def main():
    selftest()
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
