#!/usr/bin/env python3
"""Check names/unimported-files.tsv against the import graph of projects/, without building anything.

A proof file is a file `src/Statements/*Proved*.lean` of a project. The table lists every Lean file under a
project's `src/` that no proof file of that project imports, directly or through other files of the project (the
proof files themselves are not listed). This program reads the imports in the header of every Lean file, recomputes
that list, and compares it with the table row for row: the whole file, its first line included, must be what
--write would write. With --write it writes the table instead of comparing, unless it found a problem.

It also checks what the list rests on, and reports each failure as a problem:

* the directories of projects/ are the 15 of tools/projects.tsv, and there are 56 proof files in all;
* each project's lakefile.toml declares its libraries with `srcDir = "src"` and `globs`, as Lake reads them (`M` is
  the module M, `M.+` its submodules, `M.*` both); every Lean file of the project lies under src/ and belongs to one
  of them, and each of them has a file (Lake's own directory `.lake` is not looked at). The lakefile may use only
  the settings the 15 lakefiles of this repository use (`name`, `defaultTargets`, `require`, and for a library
  `name`, `srcDir`, `globs`, `leanOptions`): any other setting, such as a `srcDir` of the package or `roots` of a
  library, could change which files Lake reads, and is reported instead of being ignored;
* every header can be read;
* every import of a project's own module (one whose first component is the first component of a declared glob), in
  every file whether a proof file reaches it or not, resolves to a file. An import into a library whose files are
  all missing is therefore unresolved, not taken for an outside dependency.

The header is read by Lean's own rules and by nothing else (there is no second, looser reading):

* the grammar of `Lean.Parser.Module.header`: `module`? `prelude`? then imports, each `public`? `meta`? `import`
  `all`? and an identifier (`private` is accepted as a modifier too); the header ends at the first token that
  begins no import. An `import` followed by no identifier, or by one of the header's own keywords, is reported as a
  header that cannot be read;
* white space and comments as in `Lean.Parser.whitespace`: space, return, newline, `--` to the end of the line, and
  nested `/- ... -/` (a tab is passed over as well, though Lean refuses it); `/--` and `/-!` begin documentation,
  not a comment, and so end the header;
* identifiers as in `Lean.isIdFirst`, `Lean.isIdRest` and `«...»` (the character ranges are those of
  tools/inherited-words/rename.py): `P.A℘` is one name, `Bᵀ` is the name `B` followed by something else; a word
  is a keyword only if it is the whole identifier, so `all.Foo` is a module and `all` is not;
* a module is the file named by its components: `«P».A` and `P.A` are both P/A.lean, and `P.«a.b»` is P/a.b.lean.

The files are taken to be Lean that compiles; what the program reads in a file that Lean rejects is not specified
beyond the report just mentioned. Before anything else the program runs these rules on fixed examples (selftest
below) and stops if one fails.

usage: check_unimported.py <repository root> [--write]          (Python 3.11 or later, for tomllib)"""
import sys, os, re, tomllib

HEAD = ('module', 'prelude'); MODIFIERS = ('public', 'meta', 'private'); KEYWORDS = HEAD + MODIFIERS + ('import', 'all')


def letter_like(c):
    return ((0x3b1 <= c <= 0x3c9 and c != 0x3bb) or (0x391 <= c <= 0x3a9 and c not in (0x3a0, 0x3a3)) or 0x3ca <= c <= 0x3fb
            or 0x1f00 <= c <= 0x1ffe or 0x2100 <= c <= 0x214f or 0x1d49c <= c <= 0x1d59f
            or (0xc0 <= c <= 0xff and c not in (0xd7, 0xf7)) or 0x100 <= c <= 0x17f)


def id_first(ch):
    c = ord(ch)
    return (ch.isalpha() or ch == '_') if c < 128 else letter_like(c)


def id_rest(ch):
    c = ord(ch)
    if c < 128: return ch.isalnum() or ch in "_'!?"
    return letter_like(c) or 0x2080 <= c <= 0x2089 or 0x2090 <= c <= 0x209c or 0x1d62 <= c <= 0x1d6a or c == 0x2c7c


def skip(text, i):
    """The position after white space and comments from i on."""
    n = len(text)
    while i < n:
        if text[i] in ' \t\r\n': i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i); i = n if j < 0 else j + 1
        elif text.startswith('/-', i) and text[i + 2:i + 3] not in ('-', '!'):
            depth = 1; i += 2
            while i < n and depth:
                if text.startswith('/-', i): depth += 1; i += 2
                elif text.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
        else: break
    return i


def name_at(text, i):
    """The identifier at i as a tuple of components, and the position after it; (None, i) if there is none."""
    n = len(text); out = []
    while True:
        if text.startswith('«', i):
            j = text.find('»', i)
            if j < 0: return None, i
            out.append(text[i + 1:j]); i = j + 1
        elif i < n and id_first(text[i]):
            j = i + 1
            while j < n and id_rest(text[j]): j += 1
            out.append(text[i:j]); i = j
        else:
            return None, i
        if text.startswith('.', i) and i + 1 < n and (id_first(text[i + 1]) or text[i + 1] == '«'): i += 1
        else: return tuple(out), i


def import_spans(text):
    """The modules imported by a Lean file, each as (start, end, components): where the module name stands in the text
    and its tuple of components. Raises ValueError if an `import` is not followed by a module name."""
    def token(i):                                   # the identifier at i, written out if it is one bare word
        c, j = name_at(text, i)
        if c is None: return None, None, i, i
        bare = len(c) == 1 and text[i:j] == c[0]
        return c, (c[0] if bare else None), j, skip(text, j)
    out = []; i = skip(text, 1 if text.startswith('\ufeff') else 0)
    for kw in HEAD:
        c, w, e, j = token(i)
        if w == kw: i = j
    while True:
        c, w, e, j = token(i)
        while w in MODIFIERS: c, w, e, j = token(j)
        if w != 'import': return out
        s = j; c, w, e, k = token(s)
        if w == 'all': s = k; c, w, e, k = token(s)
        if c is None or w in KEYWORDS: raise ValueError('an import without a module name')
        out.append((s, e, c)); i = k


def imports(text):
    """The modules imported by a Lean file, each as a tuple of components (see import_spans)."""
    return [c for _, _, c in import_spans(text)]


PACKAGE_KEYS = {'name', 'defaultTargets', 'require', 'lean_lib'}; LIBRARY_KEYS = {'name', 'srcDir', 'globs', 'leanOptions'}


def libraries(lakefile):
    """The libraries a lakefile.toml declares, as (name, srcDir, globs). Raises ValueError if the file is not TOML,
    uses a setting other than those named above, or declares a library without a list of `globs`."""
    try: d = tomllib.loads(lakefile)
    except tomllib.TOMLDecodeError as e: raise ValueError(f'not TOML: {e}')
    other = sorted(set(d) - PACKAGE_KEYS)
    if other: raise ValueError(f'a setting of the package that this program does not read: {", ".join(other)}')
    libs = d.get('lean_lib', []); out = []
    if not isinstance(libs, list) or not all(isinstance(x, dict) for x in libs): raise ValueError('lean_lib is not a list of tables')
    for lib in libs:
        other = sorted(set(lib) - LIBRARY_KEYS)
        if other: raise ValueError(f"a setting of library {lib.get('name')!r} that this program does not read: {', '.join(other)}")
        g = lib.get('globs')
        if not (isinstance(g, list) and g and all(isinstance(x, str) and x for x in g)):
            raise ValueError(f"library {lib.get('name')!r} has no list of globs")
        out.append((lib.get('name'), lib.get('srcDir', '.'), g))
    return out


def glob_root(glob):
    """The module a glob is about, as components: P for `P`, `P.+` and `P.*`."""
    return tuple((glob[:-2] if glob.endswith(('.+', '.*')) else glob).split('.'))


def covers(glob, mod):
    """Lake's globs: `M` is the module M, `M.+` its submodules, `M.*` M and its submodules."""
    r = glob_root(glob)
    if glob.endswith('.+'): return len(mod) > len(r) and mod[:len(r)] == r
    if glob.endswith('.*'): return mod[:len(r)] == r
    return mod == r


def unimported(files, declared=()):
    """files: {path relative to src/, with '/': text}; declared: the roots of the project's own libraries, from its
    lakefile. Returns (proof files, unimported files, unresolved imports, files whose header cannot be read). The
    imports of every file are read and resolved first; the traversal from the proof files comes after. A module
    is the project's own if its first component is a declared root or the root of a file that is present."""
    mod = {tuple(p[:-5].split('/')): p for p in files}                   # ('P', 'A') for P/A.lean
    roots = {c[0] for c in mod} | set(declared)                           # P, Q, R, Statements, Main, ...
    graph = {}; unresolved = []; unread = []
    for p in sorted(files):
        graph[p] = []
        try: names = imports(files[p])
        except ValueError: unread.append(p); continue
        for c in names:
            if c in mod: graph[p].append(mod[c])
            elif c[0] in roots: unresolved.append((p, '.'.join(c)))     # anything else is Mathlib, Lean, ...
    proofs = sorted(p for p in files if re.fullmatch(r'Statements/[^/]*Proved[^/]*\.lean', p))
    seen = set(proofs); todo = list(proofs)
    while todo:
        for q in graph[todo.pop()]:
            if q not in seen: seen.add(q); todo.append(q)
    return proofs, sorted(set(files) - seen), unresolved, unread


def selftest():
    """Fixed examples for the reading of headers and the traversal; an AssertionError stops the program."""
    T = lambda *names: [tuple(x.split('.')) for x in names]
    cases = [
        ('import P.A\nimport P.B\n\ntheorem t : True := trivial\n', T('P.A', 'P.B')),
        ('import P.A -- a comment\nimport P.B\n', T('P.A', 'P.B')),                   # a comment after an import
        ('import P.A /- one -/ import P.B -- two\nimport P.C\n', T('P.A', 'P.B', 'P.C')),
        ('/- Copyright /- nested -/ import P.No -/\n-- import P.No\nimport P.A\n', T('P.A')),
        ('module\n\npublic import P.A\npublic meta import P.B\nimport all P.C\nmeta import P.D\n', T('P.A', 'P.B', 'P.C', 'P.D')),
        ('prelude\nimport Init.Core\n', T('Init.Core')),
        ('import P.A\nopen Foo\nimport P.No\n', T('P.A')),                            # the header has ended
        ('import P.A\n/-! import P.No -/\nimport P.No\n', T('P.A')),                  # documentation ends the header
        ('import P.A\n/-- import P.No -/\ntheorem t : True := trivial\n', T('P.A')),
        ("import P.«a b».C'\n", [('P', 'a b', "C'")]),
        ('import «P».A\nimport P.«a.b»\n', [('P', 'A'), ('P', 'a.b')]),             # quoted components
        ('import /- inside -/ P.A\npublic /- c -/ import -- d\n  P.B\n', T('P.A', 'P.B')),
        ('module\nimport all /- comment -/ P.A\n', T('P.A')),                         # a comment after `all`
        ('import all\n  P.A\n', T('P.A')),                                            # a line break after `all`
        ('import all.Foo\nimport allFoo\n', T('all.Foo', 'allFoo')),                  # `all` only as a whole word
        ('import P.A℘\nimport P.A₂\nimport P.Aé\n', T('P.A℘', 'P.A₂', 'P.Aé')),       # Lean's identifier characters
        ('import P.Bᵀ\n', T('P.B')),                                                  # ᵀ continues no identifier
        ('importFoo P.No\n', []),
        ('private theorem t : True := trivial\n', []),                                # a modifier with no import
        ('\ufeffimport P.A\r\nimport P.B\r\n', T('P.A', 'P.B')),
        ('theorem t : True := trivial\n', []),
        ('', []),
    ]
    for text, want in cases:
        got = imports(text); assert got == want, (text, got, want)
    t = 'import /- note -/ P.Old\nimport P.Old-- note\npublic import all «P».Old\n'        # where the names stand
    assert [(t[a:b], c) for a, b, c in import_spans(t)] == [('P.Old', ('P', 'Old')), ('P.Old', ('P', 'Old')), ('«P».Old', ('P', 'Old'))]
    for text in ('import', 'import all\n', 'import all\nimport P.B\n', 'import import P.A\n', 'import 1\n', 'import «P\n'):
        try: imports(text)
        except ValueError: continue
        raise AssertionError(('read without complaint', text))
    files = {'Statements/X.lean': '', 'Statements/XProved.lean': 'import Statements.X\nimport P.A -- used\nimport Mathlib\n',
             'P/A.lean': 'import P.C', 'P/B.lean': 'import P.Missing\nimport P.A', 'P/C.lean': '',
             'Main.lean': 'import Statements.XProved'}
    proofs, un, bad, unread = unimported(files)
    assert proofs == ['Statements/XProved.lean'] and un == ['Main.lean', 'P/B.lean'], (proofs, un)
    assert bad == [('P/B.lean', 'P.Missing')], bad      # an unresolved import in a file that no proof file imports
    assert unread == [], unread
    # quoted components name the same module, and a quoted import of a missing module is unresolved
    files = {'Statements/XProved.lean': 'import «P».A\nimport P.«a.b»\nimport «Mathlib».Tactic\n', 'P/A.lean': '', 'P/a.b.lean': '',
             'P/B.lean': 'import «P».«Missing»\n', 'P/C.lean': 'import all\n'}
    proofs, un, bad, unread = unimported(files)
    assert un == ['P/B.lean', 'P/C.lean'] and bad == [('P/B.lean', 'P.Missing')] and unread == ['P/C.lean'], (un, bad, unread)
    # a library that the lakefile declares and whose files are all missing: its imports are unresolved
    lake = ('name = "x"\n[[require]]\nname = "mathlib"\n[[lean_lib]]\nname = "P"\nsrcDir = "src"\nglobs = ["P.+"]\n\n'
            "[[lean_lib]]\nname = 'R'\nsrcDir = \"src\"\nglobs = ['R.+', \"Main\"]\n")
    assert libraries(lake) == [('P', 'src', ['P.+']), ('R', 'src', ['R.+', 'Main'])], libraries(lake)
    for bad_lake in ('[[lean_lib]]\nname = "P"\n', '[[lean_lib]]\nname = "P"\nglobs = []\n', '[[lean_lib]\n',
                     'srcDir = "other"\n' + lake,                                   # a srcDir of the package
                     lake + 'roots = ["R"]\n', lake + '\n[[lean_exe]]\nname = "x"\nroot = "Main"\n'):
        try: libraries(bad_lake)
        except ValueError: continue
        raise AssertionError(('read without complaint', bad_lake))
    assert covers('P.+', ('P', 'A')) and not covers('P.+', ('P',)) and covers('P.*', ('P',)) and covers('Main', ('Main',))
    assert not covers('Main', ('Main', 'A')) and not covers('P.+', ('Pa', 'A')) and glob_root('P.Q.+') == ('P', 'Q')
    files = {'Statements/XProved.lean': 'import P.A\n', 'P/A.lean': 'import R.B\nimport Mathlib\n'}
    assert unimported(files)[2] == [] and unimported(files, ['P', 'R'])[2] == [('P/A.lean', 'R.B')]
    # a proof file is a file directly in Statements/ with Proved in its name
    files = {'Statements/XProved.lean': '', 'Statements/Sub/YProved.lean': '', 'P/ZProved.lean': '', 'Statements/Approved.lean': ''}
    assert unimported(files)[0] == ['Statements/XProved.lean'], unimported(files)[0]
    # a name is read to its end: P.A℘ is not P.A
    files = {'Statements/XProved.lean': 'import P.A℘\n', 'P/A.lean': '', 'P/A℘.lean': ''}
    assert unimported(files)[1:] == (['P/A.lean'], [], []), unimported(files)


def _stop(e): raise e                               # a directory that cannot be listed stops the program: it is not skipped


def read_project(src):
    files = {}
    for d, ds, fs in os.walk(src, onerror=_stop):
        for x in ds + fs:                           # a linked directory would be passed over, and with it its files
            if os.path.islink(os.path.join(d, x)): raise ValueError('a symbolic link: ' + os.path.join(d, x))
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(d, f)
                files[os.path.relpath(p, src).replace(os.sep, '/')] = open(p, encoding='utf-8', newline='').read()
    return files


def check_project(repo, proj):
    """Reads one project. Returns (files, declared roots, problems)."""
    root = os.path.join(repo, 'projects', proj); src = os.path.join(root, 'src'); problems = []
    files = {}
    for p in (root, src):
        if os.path.islink(p): problems.append(f'a symbolic link: {p}')
    if not problems and os.path.isdir(src):
        try: files = read_project(src)
        except ValueError as e: problems.append(str(e))
    if not files: problems.append('no Lean file could be read under src/')
    for d, ds, fs in os.walk(root, onerror=_stop):  # Lean files of the project outside src/ (.lake is Lake's own)
        if d == root: ds[:] = [x for x in ds if x not in ('src', '.lake')]
        problems += [f'a Lean file outside src/: {os.path.relpath(os.path.join(d, f), root)}' for f in fs if f.endswith('.lean')]
    declared = []
    try: libs = libraries(open(os.path.join(root, 'lakefile.toml'), encoding='utf-8').read())
    except (OSError, ValueError) as e: libs = []; problems.append(f'lakefile.toml cannot be read: {e}')
    globs = []
    for name, srcdir, gs in libs:
        if srcdir != 'src': problems.append(f'library {name!r} has srcDir {srcdir!r}, not "src"')
        else: globs += gs
    declared = sorted({glob_root(g)[0] for g in globs})
    mods = {tuple(p[:-5].split('/')): p for p in files}
    for g in globs:
        if not any(covers(g, m) for m in mods): problems.append(f'the lakefile declares {g!r}, which has no file')
    stray = [p for m, p in sorted(mods.items()) if not any(covers(g, m) for g in globs)]
    if stray: problems.append(f'{len(stray)} files belong to no declared library, the first: {stray[0]}')
    return files, declared, problems


def main():
    selftest()
    if len(sys.argv) < 2 or any(a not in ('--write',) for a in sys.argv[2:]): sys.exit(__doc__.strip().split('\n')[-1])
    repo = sys.argv[1]; write = '--write' in sys.argv[2:]
    table = os.path.join(repo, 'names', 'unimported-files.tsv')
    rows = []; nproof = nfiles = 0; bad = []; unread = []; ok = True
    want = sorted(l.rstrip('\n').split('\t')[1] for l in open(os.path.join(repo, 'tools', 'projects.tsv'), encoding='utf-8') if l.strip())
    if os.path.islink(os.path.join(repo, 'projects')): print('PROBLEM: projects/ is a symbolic link'); ok = False
    have = sorted(os.listdir(os.path.join(repo, 'projects')))
    if have != want or len(want) != 15:
        print('PROBLEM: projects/ has', have, 'and tools/projects.tsv lists', want); ok = False
    for proj in have:
        if not os.path.isdir(os.path.join(repo, 'projects', proj)): continue
        files, declared, problems = check_project(repo, proj); nfiles += len(files)
        for x in problems: print('PROBLEM:', proj + ':', x)
        ok = ok and not problems
        proofs, un, unresolved, cannot = unimported(files, declared)
        nproof += len(proofs); bad += [(proj,) + u for u in unresolved]; unread += [(proj, p) for p in cannot]
        rows += [(proj, 'src/' + p) for p in un]
    rows.sort()
    print(f'projects: {len(have)} | Lean files: {nfiles} | proof files: {nproof} | files that no proof file imports: {len(rows)}')
    if nproof != 56: print('PROBLEM: expected 56 proof files'); ok = False
    for b in bad[:20]: print('PROBLEM: import does not resolve:', *b)
    for u in unread[:20]: print('PROBLEM: header cannot be read (an import without a module name):', *u)
    print(f'imports of a project module that do not resolve: {len(bad)} | headers that cannot be read: {len(unread)}')
    ok = ok and not bad and not unread
    serial = 'project\tfile\n' + ''.join(f'{a}\t{b}\n' for a, b in rows)        # the table, as it is written
    if write:
        if not ok: print('not written: there are problems'); sys.exit(1)
        names = os.path.dirname(os.path.abspath(table))
        if os.path.islink(names) or not os.path.isdir(names): print('not written: names/ is missing or is a symbolic link'); sys.exit(1)
        import tempfile                             # written beside and moved into place: a link standing at the table's name is replaced, not followed
        fd, tmp = tempfile.mkstemp(prefix='.unimported-files.', dir=names)
        with os.fdopen(fd, 'w', encoding='utf-8', newline='') as f: f.write(serial)
        os.chmod(tmp, 0o644); os.replace(tmp, table)
        print('written:', table)
    else:
        text = open(table, encoding='utf-8', newline='').read(); lines = text.split('\n')
        if lines[0] != 'project\tfile': print('PROBLEM: the first line of the table is not `project<tab>file`')
        listed = [tuple(l.split('\t')) for l in lines[1:] if l]
        exist = sum(os.path.isfile(os.path.join(repo, 'projects', a, b)) for a, b in listed)
        print(f'the table lists {len(listed)} files, of which {exist} exist')
        missing = sorted(set(rows) - set(listed)); extra = sorted(set(listed) - set(rows))
        for r in missing[:20]: print('PROBLEM: not imported by a proof file, but not in the table:', *r)
        for r in extra[:20]: print('PROBLEM: in the table, but imported by a proof file or absent:', *r)
        same = text == serial
        if not missing and not extra and listed != rows: print('PROBLEM: the table has the right files in another order or twice')
        elif listed == rows and not same: print('PROBLEM: the table has the right rows but is not the file that --write writes')
        print(f'table equal to the computed list: {"yes" if same else "NO"} ({len(set(rows) & set(listed))} of {len(rows)})')
        ok = ok and same and exist == len(listed)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
