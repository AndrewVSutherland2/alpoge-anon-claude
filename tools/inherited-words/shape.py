"""Compare a regenerated tree with the published one (rename/trees/final): the same files up to the module renames, the
same number of lines in each, and in every changed line nothing but names differs.

A line is cut into names and the text between them. A name is an identifier as Lean reads it, dotted components and
`«...»` included (Lean.isIdFirst, Lean.isIdRest; the character ranges are those of rename.py), so that `Foo.bar` and
`bar` are each one name and a qualification added or removed is a change of a name. Everything else is text between
names: spaces and indentation, punctuation, operators, and every digit that does not continue a name, so `1.2` and
`12` are different text. For a changed line the check is:

* the text between the names is the same, byte for byte, in the two lines, at the same places (hence the same number
  of names): no difference of spacing, punctuation or number passes;
* no name that changed is a reserved word of Lean, before or after: a keyword replaced by another word, or a word
  by a keyword, is not a renaming.

A project whose directory is missing or has no Lean file in either tree is a problem, as is a file of one tree
without its partner in the other. The fixed examples of selftest() run first. Exit status 1 if there is any problem.
usage: shape.py <tag>"""
import sys, os, re, pickle, collections
sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
W2 = '/home/claude/grh/levent/rename2'

RESERVED = set('''theorem lemma def abbrev instance structure class inductive namespace section end open variable universe
import private protected noncomputable by fun let have show from at with using in if then else match do where deriving
extends set_option attribute local scoped export mutual partial unsafe opaque axiom example macro syntax notation infix
infixl infixr prefix postfix calc suffices Type Sort Prop forall sorry this public meta module prelude termination_by
decreasing_by omit include hiding renaming mut for return universe variables macro_rules elab initialize'''.split())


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


def name_end(text, i):
    """The position after the name that begins at i, or i if none does."""
    n = len(text); j = i
    while True:
        if text.startswith('«', j):
            k = text.find('»', j)
            if k < 0: return i if j == i else j - 1
            j = k + 1
        elif j < n and id_first(text[j]):
            j += 1
            while j < n and id_rest(text[j]): j += 1
        else: return i if j == i else j - 1
        if text.startswith('.', j) and j + 1 < n and (id_first(text[j + 1]) or text[j + 1] == '«'): j += 1
        else: return j


def cut(line):
    """(the names of the line, the text between them): between[k] precedes names[k], and between has one more entry.
    A name begins only where no name character precedes it, so the digits and letters of `12a` are text."""
    names = []; between = []; i = s = 0; n = len(line)
    while i < n:
        j = name_end(line, i) if (i == 0 or not id_rest(line[i - 1]) or i == s) else i
        if j == i: i += 1; continue
        between.append(line[s:i]); names.append(line[i:j]); i = s = j
    between.append(line[s:])
    return names, between


def line_problem(x, y):
    """None if the changed line y is x with names replaced, else what is wrong."""
    nx, bx = cut(x); ny, by = cut(y)
    if bx != by: return 'the text between the names differs'
    for u, v in zip(nx, ny):
        if u != v and (u in RESERVED or v in RESERVED): return f'a reserved word changes: {u} -> {v}'
    return None


def selftest():
    assert cut('theorem Foo.bar (h : a₁ ≤ 12) : x.1 = «a b».c := by simp [h.2]') == (
        ['theorem', 'Foo.bar', 'h', 'a₁', 'x', '«a b».c', 'by', 'simp', 'h'],
        ['', ' ', ' (', ' : ', ' ≤ 12) : ', '.1 = ', ' := ', ' ', ' [', '.2]'])
    ok = [('  exact Foo.bar h', '  exact bar h'), ('theorem old_name : P := h', 'theorem newName : P := h'), ("x.foo'", 'x.baz'),
          ('import P.A.B', 'import P.C.D'), ('open A B in', 'open A.C D in'), ('(h₁ : Aᵀ = B)', '(h₂ : Cᵀ = D)')]
    for x, y in ok: assert line_problem(x, y) is None, (x, y, line_problem(x, y))
    bad = [('def x : ℚ := 1.2', 'def x : ℚ := 12'),              # a number
           ('def x : ℚ := 1.2', 'def y : ℚ := 1.3'), ('a 1 2', 'b 12'), ('f x', 'f  y'), ('  exact h', ' exact g'),      # spacing
           ('theorem a : P := h', 'lemma a : P := h'), ('h a', 'by a'), ('x.1', 'y.2'), ('Aᵀ', 'Bᴴ'), ('a + b', 'a * c'),
           ('foo bar', 'foo.bar'), ('f (x)', 'f x'), ('f 2', 'f 3'), ('x^2', 'x^3')]
    for x, y in bad: assert line_problem(x, y) is not None, (x, y)
    assert cut('12a 3') == ([], ['12a 3']) and cut('') == ([], ['']) and cut('a.2.b') == (['a', 'b'], ['', '.2.', ''])
    assert line_problem('h2 a₁2', 'h3 a₁3') is None          # digits inside a name belong to the name


def main():
    selftest()
    TAG = sys.argv[1]
    mp = pickle.load(open(W2 + '/data/map-new.pkl', 'rb')); F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
    tot = collections.Counter(); bad = []
    for pr in PD:
        new = f'{W2}/trees/{TAG}/{pr}'; old = f'{WORK}/trees/final/{pr}'
        mo, mn = F['modmap'].get(pr, {}), mp['modmap'].get(pr, {})
        pairs = {}
        for b in set(mo) | set(mn):
            pairs[mo.get(b, b).replace('.', '/') + '.lean'] = mn.get(b, mo.get(b, b)).replace('.', '/') + '.lean'
        seen = set(); nold = 0
        for root, ds, fs in os.walk(old):
            for f in fs:
                if not f.endswith('.lean'): continue
                nold += 1
                ro = os.path.relpath(os.path.join(root, f), old); rn = pairs.get(ro, ro); seen.add(rn)
                pn = os.path.join(new, rn)
                if not os.path.exists(pn): bad.append((pr, ro, 'missing in the new tree as ' + rn)); continue
                a = open(os.path.join(old, ro), encoding='utf-8', newline='').read(); b = open(pn, encoding='utf-8', newline='').read()
                tot['files'] += 1
                if rn != ro: tot['files renamed'] += 1
                if a == b: continue
                tot['files changed'] += 1
                la = a.split('\n'); lb = b.split('\n')
                if len(la) != len(lb): bad.append((pr, ro, f'line count {len(la)} -> {len(lb)}')); continue
                for i, (x, y) in enumerate(zip(la, lb)):
                    if x == y: continue
                    tot['lines changed'] += 1
                    why = line_problem(x, y)
                    if why: bad.append((pr, ro, i + 1, why, x[:120], y[:120]))
                    else: tot['names changed'] += sum(u != v for u, v in zip(cut(x)[0], cut(y)[0]))
        if not os.path.isdir(old) or not os.path.isdir(new) or nold == 0: bad.append((pr, 'a tree is missing or has no Lean file'))
        extra = 0
        for root, ds, fs in os.walk(new):
            for f in fs:
                if f.endswith('.lean') and os.path.relpath(os.path.join(root, f), new) not in seen: extra += 1
        if extra: bad.append((pr, 'extra files', extra))
    if tot['files'] == 0: bad.append(('no file was compared',))
    print(dict(tot)); print('problems:', len(bad))
    for x in bad[:25]: print('  ', x)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
