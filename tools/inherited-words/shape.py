"""Compare a regenerated tree with the published one (rename/trees/final): the same files up to the module renames, the
same number of lines in each, and in every changed line nothing but names differs.

A file is cut into names and the text around them. A name is an identifier as Lean reads it, dotted components and
`«...»` included (Lean.isIdFirst, Lean.isIdRest; the character ranges are those of rename.py), so that `Foo.bar` and
`bar` are each one name and a qualification added or removed is a change of a name. Only code has names: what stands
in a comment (`--` to the end of the line, nested `/- ... -/`, documentation included), in a string literal (escapes
and line breaks included; raw strings `r"..."` and `r#"..."#` too) or in a character literal is text, and so are spaces and indentation, punctuation,
operators and numbers with any letters attached to them, so that `1.2` and `12`, or `"one"` and `"two"`, are different
text. For a changed line the check is:

* the text around the names is the same, byte for byte, in the two lines, at the same places (hence the same number
  of names): no difference of spacing, punctuation, number, string or comment passes;
* no name that changed is a keyword of Lean, before or after: neither a token of Lean's token table nor a word that
  begins a tactic or another kind of syntax (`trivial`, `admit`, `simp`), as Lean itself lists them with Mathlib
  imported (lean-keywords.tsv, written by TokenDump.lean). Every listed word that the cutting reads as a name counts,
  by the same grammar, so the tokens that are letters (`ℕ`, `ℤ`, `ℝ`) are keywords too. A listed keyword that has
  punctuation as well as letters (`#check`, `#eval`) is one fixed piece of text, so its letters are not a name. A keyword replaced by another word, or a word by a
  keyword, is not a renaming. The one exception, counted apart: a declaration or field that the review itself
  renamed to a word that is also a keyword (`congr`), by the pair (old word, new word) recorded in the map.

An interpolated string (`s!"..."`) is refused as not supported, since code and further strings stand inside it; the
tree has none.

One kind of line is excepted and counted apart: the declaration of a local notation that the review renamed, because
the name of a notation is the string of its declaration. It must be a declaration in code: `notation`, after `local`
or `scoped` if any, directly followed by `"old" =>`, becoming `"new" =>` for a pair recorded in the map, with the
rest of the line unchanged. The same words in a comment are not excepted.

A project whose directory is missing or has no Lean file in either tree is a problem, as is a file of one tree
without its partner in the other. The fixed examples of selftest() run first. Exit status 1 if there is any problem.
usage: shape.py <tag>"""
import sys, os, re, pickle, collections
sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
W2 = '/home/claude/grh/levent/rename2'

# Lean's keywords with Mathlib imported, as Lean itself lists them (lean-keywords.tsv, written by TokenDump.lean in a built
# project): the tokens of the parser's token table, and the words that begin a parser of some syntax category. The second
# list is where the names of tactics are (`trivial`, `admit`, `simp`, ...): they are not tokens of the table.
HERE = os.path.dirname(os.path.abspath(__file__))
ALL_KEYWORDS = {w for _, w in (l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'lean-keywords.tsv'), encoding='utf-8'))}


# Lean's identifier characters (Lean.isIdFirst, Lean.isIdRest), as character classes; the ranges are those of rename.py
LL = ('\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f'
      '\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff\u0100-\u017f')
FIRST = '[A-Za-z_' + LL + ']'
REST = "[A-Za-z0-9_'!?" + LL + '\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]'
COMPONENT = f'(?:«[^»\n]*»|{FIRST}{REST}*)'
# Lean's keywords that are not names but have a letter in them (`#check`, `#eval`, `binop%`, `congr(`): each is one fixed
# token, as for Lean, so that the letters in it are not read as a name; the longest that fits is taken
_FIXED = sorted((w for w in ALL_KEYWORDS if not re.fullmatch(f'{COMPONENT}(?:\\.{COMPONENT})*', w) and re.search(FIRST, w)), key=lambda w: (-len(w), w))
assert {'#check', '#eval', '#print'} <= set(_FIXED), len(_FIXED)
# looked up at each name: by the first name character of the keyword, (how far into the keyword it stands, the keyword)
_FIRST_RE = re.compile(FIRST)
FIXED_AT = {}
for _w in _FIXED: FIXED_AT.setdefault(_w[_FIRST_RE.search(_w).start()], []).append((_FIRST_RE.search(_w).start(), _w))
TOKEN = re.compile(
    r'(?P<line>--[^\n]*)'                                             # a comment to the end of the line
    r'|(?P<block>/-)'                                                 # a block comment or documentation: to its matching -/
    r'|(?P<raw>r(?P<h>#*)".*?(?:"(?P=h)|\Z))'                         # a raw string: r"..." or r#"..."#, nothing escaped
    r'|(?P<str>"(?:\\.|[^"\\])*(?:"|\Z))'                             # a string literal, escapes and line breaks included
    r"|(?P<chr>'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])')"   # a character literal
    f'|(?P<num>[0-9]{REST}*)'                                         # a number, with any letters attached to it
    f'|(?P<name>{COMPONENT}(?:\\.{COMPONENT})*)', re.S)
NEST = re.compile(r'/-|-/')
# the keywords that the cutting below reads as a name: by the same grammar, so that `ℕ` and `ℤ`, which are tokens of Lean
# and letters to the cutter, are keywords here like `theorem` and `trivial`
NAME_RE = re.compile(f'{COMPONENT}(?:\\.{COMPONENT})*')
KEYWORDS = {w for w in ALL_KEYWORDS if NAME_RE.fullmatch(w)}
assert {'theorem', 'by', 'sorry', 'admit', 'trivial', 'simp', 'exact', 'ℕ', 'ℤ', 'ℝ'} <= KEYWORDS and len(KEYWORDS) > 900, len(KEYWORDS)


class Unsupported(Exception): pass


def name_spans(text):
    """The (start, end) of every name of a Lean text that stands in code: not in a comment, a string or a character.
    Raises Unsupported for an interpolated string (`s!"..."`, `m!"..."`, ...): the code inside its braces, with strings
    of its own, is not read here, and the tree has none."""
    out = []; i = 0; n = len(text)
    while True:
        m = TOKEN.search(text, i)
        if not m: return out
        if m.lastgroup in ('str', 'raw') and out and out[-1][1] == m.start() and text[out[-1][1] - 1] == '!':
            raise Unsupported('an interpolated string at character %d' % m.start())
        if m.lastgroup == 'block':
            depth = 1; i = m.end()
            while depth:
                k = NEST.search(text, i)
                if not k: return out                    # an unfinished comment runs to the end
                depth += 1 if k.group() == '/-' else -1; i = k.end()
            continue
        if m.lastgroup == 'name':
            a = m.start(); fixed = None
            for off, w in FIXED_AT.get(text[a], ()):         # longest first: a keyword that takes in the start of this name
                if a - off >= i and text.startswith(w, a - off): fixed = a - off + len(w); break
            if fixed is not None: i = fixed; continue        # the keyword is text; go on after it
            out.append(m.span())
        i = m.end()


def code_only(text):
    """The text with every comment, string and character literal blanked: each of their characters but the line breaks
    becomes a space, so that what is left is code, at its own lines and columns."""
    out = list(text); i = 0; n = len(text)
    def blank(a, b):
        for j in range(a, b):
            if out[j] != '\n': out[j] = ' '
    while True:
        m = TOKEN.search(text, i)
        if not m: return ''.join(out)
        if m.lastgroup == 'block':
            depth = 1; j = m.end()
            while depth:
                k = NEST.search(text, j)
                if not k: j = n; break                  # an unfinished comment runs to the end
                depth += 1 if k.group() == '/-' else -1; j = k.end()
            blank(m.start(), j); i = j; continue
        if m.lastgroup in ('line', 'raw', 'str', 'chr'): blank(m.start(), m.end())
        i = m.end()


def comment_mask(text):
    """For each character of a Lean text, 1 if it stands in a comment (`--` to the end of the line, or a block comment
    or documentation to its matching `-/`), else 0; read by the same token rules as name_spans."""
    mask = bytearray(len(text)); i = 0; n = len(text)
    while True:
        m = TOKEN.search(text, i)
        if not m: return mask
        if m.lastgroup == 'block':
            depth = 1; j = m.end()
            while depth:
                k = NEST.search(text, j)
                if not k: j = n; break                  # an unfinished comment runs to the end
                depth += 1 if k.group() == '/-' else -1; j = k.end()
            mask[m.start():j] = b'\x01' * (j - m.start()); i = j; continue
        if m.lastgroup == 'line': mask[m.start():m.end()] = b'\x01' * (m.end() - m.start())
        i = m.end()


def renamed_in_comment(x, y, mx, my, pairs, recorded=frozenset()):
    """Is line y the line x with nothing changed but names, where every name that changes inside a comment is a
    declaration that was renamed, cited by its new name? x, y: the old and the new line; mx, my: their comment masks;
    pairs: the (old word, new word) of every renamed declaration, field and helper. A comment that the edits wrote
    cites the theorem it is about (a documentation comment that begins with the theorem's name), and the renaming carries the
    citation along. Every other character of the comment is the same, and what stands in code on the line is judged
    as on any other line."""
    tx = list(NAME_RE.finditer(x)); ty = list(NAME_RE.finditer(y))
    if len(tx) != len(ty): return False
    px = py = 0; seen = False
    for u, v in zip(tx, ty):
        if x[px:u.start()] != y[py:v.start()]: return False
        px, py = u.end(), v.end()
        if u.group() == v.group(): continue
        cx, cy = all(mx[u.start():u.end()]), all(my[v.start():v.end()])
        if cx != cy: return False
        if cx:
            a, b = u.group().split('.'), v.group().split('.')
            if len(a) != len(b) or any(p != q and (p, q) not in pairs for p, q in zip(a, b)): return False
            seen = True
    if x[px:] != y[py:] or not seen: return False
    codex = ''.join(ch for k, ch in enumerate(x) if not mx[k]); codey = ''.join(ch for k, ch in enumerate(y) if not my[k])     # the line without its comments
    return codex == codey or line_problem(codex, codey, recorded) is None


def cut_lines(text):
    """For each line of a text: (its names in code, the text around them); the second list has one more entry."""
    spans = name_spans(text); out = []; k = 0; start = 0
    for line in text.split('\n'):
        end = start + len(line); names = []; between = []; s = start
        while k < len(spans) and spans[k][0] < end:
            a, b = spans[k]; between.append(text[s:a]); names.append(text[a:b]); s = b; k += 1
        between.append(text[s:end]); out.append((names, between)); start = end + 1
    return out


def cut(line): return cut_lines(line)[0]


def pair_problem(cx, cy, recorded=frozenset()):
    """None if a changed line is the old one with names replaced, else what is wrong; cx, cy as cut_lines gives them.
    recorded: the (old word, new word) pairs that the review decided for declarations and fields."""
    (nx, bx), (ny, by) = cx, cy
    if bx != by: return 'the text between the names differs'
    for u, v in zip(nx, ny):
        if u != v and (u in KEYWORDS or v in KEYWORDS) and (u, v) not in recorded: return f'a keyword of Lean changes: {u} -> {v}'
    return None


def line_problem(x, y, recorded=frozenset()):
    try: return pair_problem(cut(x), cut(y), recorded)
    except Unsupported as e: return str(e)


_BLOCK = re.compile(r"(?<![\w'.])(?:by|calc)\s+(?=\S)"); _SEMI = re.compile(r"(?:<;>|;)\s*(?=\S)")
def reindented(la, lb, i, recorded=frozenset()):
    """Is line i, whose indentation changed too, moved as the one layout rule of the renaming allows, and not otherwise?
    The new line has k more leading spaces and beyond them differs from the old one in names only. Above it, with no
    line in between that is indented as little as that one, stands a line on which a tactic block begins (`by` or `calc`
    followed by a tactic) after names that grew, together by at least k. And line i continues that block: it began at
    or right of the column where the block began; or it has a tactic after `;` and is the very next line, or stands
    inside a bracket that the block left open. (Lean reads a tactic block by its column, so such a line has to move
    with the block; a line further down in the enclosing block does not, and one moved there would change the proof.)"""
    x, y = la[i], lb[i]; xo, yo = len(x) - len(x.lstrip(' ')), len(y) - len(y.lstrip(' ')); k = yo - xo
    if k <= 0 or not x.strip() or line_problem(x.lstrip(' '), y.lstrip(' '), recorded): return False
    low = xo; j = i - 1; nxt = True; steps = 0
    while j >= 0 and low > 0 and steps < 400:
        p = la[j]; steps += 1
        if not p.strip(): j -= 1; continue
        pi = len(p) - len(p.lstrip(' '))
        if pi < low:                                      # every line between this one and line i is indented more than it
            low = pi
            if p != lb[j] and not line_problem(p, lb[j], recorded):
                (nx, bx), (ny, _) = cut(p), cut(lb[j]); pos = len(bx[0]); starts = []
                for t, u in enumerate(nx): starts.append(pos); pos += len(u) + len(bx[t + 1])
                for m in _BLOCK.finditer(p):
                    col = m.end(); grew = sum(len(ny[t]) - len(nx[t]) for t in range(len(nx)) if starts[t] < col)
                    if grew < k: continue
                    if xo >= col: return True
                    depth = 0
                    for q in [p[col:]] + [l for l in la[j + 1:i]]:
                        for ch in q:
                            if ch in '([{⟨': depth += 1
                            elif ch in ')]}⟩': depth = max(depth - 1, 0)
                    if any(col <= mm.end() < col + grew for mm in _SEMI.finditer(x)) and (nxt or depth > 0): return True
        nxt = False; j -= 1
    return False


_BY = re.compile(r"(?<![\w'.])by\s+(?=\S)")
def moved_left(la, lb, i, recorded=frozenset(), _level=0):
    """Is line i, whose indentation shrank, moved as the other layout rule of the renaming allows, and not otherwise?
    The new line has k fewer leading spaces and beyond them differs from the old one in names only. Above it, with no
    line in between that is indented as little as that one, stands either a line on which a tactic block begins (`by`
    followed by a tactic) after names that got shorter, together by exactly k, with line i beginning at exactly the
    column where the block began (a tactic of that block: Lean accepts it after a line break only at the block's own
    column, so it has to move with the block); or a line that was itself moved left by k in this way, which line i
    continues."""
    x, y = la[i], lb[i]; xo, yo = len(x) - len(x.lstrip(' ')), len(y) - len(y.lstrip(' ')); k = xo - yo
    if k <= 0 or not x.strip() or line_problem(x.lstrip(' '), y.lstrip(' '), recorded): return False
    low = xo; j = i - 1; steps = 0
    while j >= 0 and low > 0 and steps < 400:
        p = la[j]; steps += 1
        if not p.strip(): j -= 1; continue
        pi = len(p) - len(p.lstrip(' '))
        if pi < low:                                      # every line between this one and line i is indented more than it
            low = pi
            q = lb[j]
            if len(q) - len(q.lstrip(' ')) == pi - k and _level < 40 and moved_left(la, lb, j, recorded, _level + 1): return True
            if p != q and not line_problem(p, q, recorded):
                (nx, bx), (ny, _) = cut(p), cut(q); pos = len(bx[0]); starts = []
                for t, u in enumerate(nx): starts.append(pos); pos += len(u) + len(bx[t + 1])
                for m in _BY.finditer(p):
                    col = m.end(); shrank = sum(len(nx[t]) - len(ny[t]) for t in range(len(nx)) if starts[t] < col)
                    if shrank == k and xo == col: return True
        j -= 1
    return False


def notation_renamed(cx, cy, notation):
    """Whether a line pair is the declaration of a local notation that the review renamed, and nothing else: in code,
    `notation` (after `local` or `scoped`, if any) directly followed by the string `"old"` and `=>`, the new line being
    the same with `"new"` for a pair (old, new) of the map. A comment that looks like one has no names and is not."""
    (nx, bx), (ny, by) = cx, cy
    if nx != ny or len(bx) != len(by): return False
    for k, w in enumerate(nx[:2]):
        if w == 'notation' and all(v in ('local', 'scoped') for v in nx[:k]) and all(b == (' ' if j else bx[0]) and b.strip() == '' for j, b in enumerate(bx[:k + 1])):
            for o, n in notation.items():
                head_o, head_n = f' "{o}" =>', f' "{n}" =>'
                if bx[k + 1].startswith(head_o) and by[k + 1] == head_n + bx[k + 1][len(head_o):] and bx[:k + 1] == by[:k + 1] and bx[k + 2:] == by[k + 2:]:
                    return True
    return False


def selftest():
    _x = "/-- `sizeDepth_3` for an arbitrary function `f` in place of `rankLePow (g + 1)`. -/"; _y = "/-- `iterate_le_size_depth` for an arbitrary function `f` in place of `explicitGrowth (g + 1)`. -/"
    _p = frozenset({('sizeDepth_3', 'iterate_le_size_depth'), ('rankLePow', 'explicitGrowth')}); _m = lambda t: comment_mask(t)
    assert renamed_in_comment(_x, _y, _m(_x), _m(_y), _p) and not renamed_in_comment(_x, _y, _m(_x), _m(_y), frozenset({('sizeDepth_3', 'iterate_le_size_depth')}))
    assert not renamed_in_comment(_x, _y.replace('arbitrary', 'any'), _m(_x), _m(_y.replace('arbitrary', 'any')), _p) and not renamed_in_comment(_x, _x, _m(_x), _m(_x), _p)
    _s = 'example : s = "see rankLePow" := rfl  -- rankLePow'; _t = 'example : s = "see explicitGrowth" := rfl  -- explicitGrowth'
    assert not renamed_in_comment(_s, _t, _m(_s), _m(_t), _p)                   # a name in a string is not a citation in a comment
    _c = 'theorem rankLePow_le : True := trivial  -- see `rankLePow`'; _d = 'theorem explicitGrowth_le : True := trivial  -- see `explicitGrowth`'
    assert renamed_in_comment(_c, _d, _m(_c), _m(_d), _p) and not renamed_in_comment(_c, _d.replace(': True', ' : True'), _m(_c), _m(_d.replace(': True', ' : True')), _p)
    _a = ['  have hAB : 0 < s := by linarith [mul_pos (by simp : 0 < a)', '                                     (by simp : 0 < b)]', '  exact foo', '', '  · have hb : f a = a := by simp [f, g]', '    have h1 := h hb', '    rcases h1 with rfl | rfl                                           <;> decide']
    _b = ['  have hABCD : 0 < s := by linarith [mul_pos (by simp : 0 < a)', '                                       (by simp : 0 < b)]', '  exact foo', '', '  · have hb : fLonger a = a := by simp [fLonger, g]', '    have h1 := h hb', '      rcases h1 with rfl | rfl                                           <;> decide']
    assert reindented(_a, _b, 1) and not reindented(_a, _b, 6) and not reindented(_a, _b, 2) and not reindented(_a, _a, 1)
    _c = list(_b); _c[1] = '                                         (by simp : 0 < b)]'; assert not reindented(_a, _c, 1)       # moved by more than the name grew
    _e = ['    differentiableOnEqExp e (Nat.cast_nonneg e) (by have : (e : ℝ) ≤ g := by exact_mod_cast he', '                                                    linarith)', '  exact foo']
    _f = ['    argumentInProof_397 e (Nat.cast_nonneg e) (by have : (e : ℝ) ≤ g := by exact_mod_cast he', '                                                  linarith)', '  exact foo']
    assert moved_left(_e, _f, 1) and not moved_left(_e, _e, 1) and not moved_left(_e, _f, 2) and not reindented(_e, _f, 1)
    _g = list(_f); _g[1] = '                                                 linarith)'; assert not moved_left(_e, _g, 1)                # moved by more than the name shrank
    _h = list(_e); _h[1] = '                                                      linarith)'; _i = list(_f); _i[1] = '                                                    linarith)'
    assert not moved_left(_h, _i, 1)                                    # a line that did not stand at the column of the block is not moved
    _j = _e[:2] + ['                                                      (by simp)', '  exact foo']; _k = _f[:2] + ['                                                    (by simp)', '  exact foo']
    assert moved_left(_j, _k, 2) and not moved_left(_j, _f[:2] + ['                                                   (by simp)', '  exact foo'], 2)      # the continuation of a moved line moves with it, by as much
    _t = 'a -- private theorem x\n/- theorem y /- nested -/ still -/ theorem «z» : "theorem w" = \'t\' := r#"theorem v"# -- end'
    _c = code_only(_t)                               # what is left is the code, each piece where it stood
    assert _c.split() == ['a', 'theorem', '«z»', ':', '=', ':='] and [i for i, ch in enumerate(_c) if ch == '\n'] == [i for i, ch in enumerate(_t) if ch == '\n'], repr(_c)
    assert all(_c[i] == _t[i] or _c[i] == ' ' for i in range(len(_t))) and _c.index('theorem') == _t.index('theorem «z»')
    assert len(code_only(_t)) == len(_t) and code_only('x /- open') == 'x ' + ' ' * 7
    assert cut('theorem Foo.bar (h : a₁ ≤ 12) : x.1 = «a b».c := by simp [h.2]') == (
        ['theorem', 'Foo.bar', 'h', 'a₁', 'x', '«a b».c', 'by', 'simp', 'h'],
        ['', ' ', ' (', ' : ', ' ≤ 12) : ', '.1 = ', ' := ', ' ', ' [', '.2]'])
    ok = [('  exact Foo.bar h', '  exact bar h'), ('theorem old_name : P := h', 'theorem newName : P := h'), ("x.foo'", 'x.baz'),
          ('import P.A.B', 'import P.C.D'), ('open A B in', 'open A.C D in'), ('(h₁ : Aᵀ = B)', '(h₂ : Cᵀ = D)'), ('h2 a₁2', 'h3 a₁3'),
          ('def f := g "same" x -- note', 'def k := m "same" y -- note'), ("def c := f 'a' x'", "def d := g 'a' y'")]
    for x, y in ok: assert line_problem(x, y) is None, (x, y, line_problem(x, y))
    bad = [('def x : ℚ := 1.2', 'def x : ℚ := 12'),              # a number
           ('def x : ℚ := 1.2', 'def y : ℚ := 1.3'), ('a 1 2', 'b 12'), ('f x', 'f  y'), ('  exact h', ' exact g'),      # spacing
           ('theorem a : P := h', 'lemma a : P := h'), ('h a', 'by a'), ('x.1', 'y.2'), ('Aᵀ', 'Bᴴ'), ('a + b', 'a * c'),
           ('example : True := by trivial', 'example : True := by admit'), ('  exact foo h', '  apply foo h'), ('  exact foo', '  exact sorry'),
           ('def x : ℕ := 1', 'def x : ℤ := 1'), ('(x : ℝ)', '(x : ℂ)'), ('(n : ℕ)', '(n : foo)'),                      # tokens that are letters
           ('#check 1', '#eval 1'), ('#print axioms foo', '#eval axioms foo'), ('#check foo', '#reduce foo'),                # commands with punctuation
           ('  simp [foo]', '  simp_all [foo]'), ('theorem foo : P := h', 'theorem congr : P := h'),          # keywords, tactics included
           ('foo bar', 'foo.bar'), ('f (x)', 'f x'), ('f 2', 'f 3'), ('x^2', 'x^3'),
           ('def x := "one1"', 'def x := "two2"'), ('def x := "a \\" one"', 'def x := "a \\" two"'),       # inside a string
           ("def c := 'a'", "def c := 'b'"), ('f x -- uses one', 'f x -- uses two'), ('/- see one -/ f', '/- see two -/ f'),
           ('f 0x1f', 'f 0x2f'), ('f 12a', 'f 12b'),
           ('def x := r#"say "one" now"#', 'def x := r#"say "two" now"#'), ('def x := r"one"', 'def x := r"two"'),          # raw strings
           ('def x := r##"a "# one"##', 'def x := r##"a "# two"##'), ('f s!"{one}"', 'f s!"{two}"'),
           ('def f := s!"{f "one"}"', 'def f := s!"{f "two"}"'), ('throwError m!"a {b}"', 'throwError m!"a {c}"')]       # interpolated: refused
    for x, y in bad: assert line_problem(x, y) is not None, (x, y)
    assert cut('12a 3') == ([], ['12a 3']) and cut('') == ([], ['']) and cut('a.2.b') == (['a', 'b'], ['', '.2.', ''])
    # a string and a comment that run over lines: the names inside are text on every line they cover
    t = 'def a := "one\ntwo" b\n/- c /- d -/\ne -/ f -- g\nh'
    assert [n for n, _ in cut_lines(t)] == [['def', 'a'], ['b'], [], ['f'], ['h']], cut_lines(t)
    assert cut("x' 'y' z") == (["x'", 'z'], ['', " 'y' ", ''])
    # the declaration of a renamed notation: in code only, with the string directly after `notation`
    N = {'old_9': 'newX'}
    for x, y, want in [('local notation "old_9" => (Polynomial.X : Polynomial ℕ)', 'local notation "newX" => (Polynomial.X : Polynomial ℕ)', True),
                       ('  notation "old_9" => f x', '  notation "newX" => f x', True), ('scoped notation "old_9" => f', 'scoped notation "newX" => f', True),
                       ('-- notation "old_9" => X', '-- notation "newX" => X', False), ('/- local notation "old_9" => X -/', '/- local notation "newX" => X -/', False),
                       ('local notation "old_9" => f "old_9"', 'local notation "newX" => f "newX"', False), ('local notation "old_9" => f 1', 'local notation "newX" => f 2', False),
                       ('local notation "other" => f', 'local notation "newX" => f', False), ('def notation "old_9" => f', 'def notation "newX" => f', False),
                       ('local notation:50 "old_9" => f', 'local notation:50 "newX" => f', False)]:
        assert notation_renamed(cut(x), cut(y), N) == want, (x, y)
    # a keyword as a new name passes only as a renaming the review recorded for a declaration or field
    assert line_problem('theorem foo : P := h', 'theorem congr : P := h', {('foo', 'congr')}) is None
    assert line_problem('  exact foo', '  exact sorry', {('foo', 'congr')}) is not None
    assert cut('bar"one" r"two" xr') == (['bar', 'xr'], ['', '"one" r"two" ', ''])        # r begins a raw string only as a word of its own
    assert cut('#check foo') == (['foo'], ['#check ', '']) and line_problem('#check foo', '#check bar') is None


def _stop(e): raise e                               # a directory that cannot be listed stops the program: it is not skipped


def main():
    selftest()
    if len(sys.argv) != 2: sys.exit('usage: shape.py <tag>')
    sys.path.insert(0, HERE)
    from tagdirs import checked_tag, tag_map
    TAG = checked_tag(sys.argv[1])                       # before anything of the tag is opened
    mapfile = tag_map(TAG)                               # the map this tree was regenerated with (regen.sh), not data/map-new.pkl
    mp = pickle.load(open(mapfile, 'rb')); F = pickle.load(open(WORK + '/data/map-final.pkl', 'rb'))
    NOTATION = mp.get('notation', {})                 # the local notations renamed by the review: old word -> new word
    RECORDED = frozenset((d['cur'], d['new']) for d in mp['dec'].values() if d['new'] != d['cur'])    # declarations and fields
    # the same, with the names that follow a renamed declaration (the helper lemmas of the edits among them)
    PAIRS = RECORDED | frozenset((v['current_word'], v['new_name']) for v in mp.get('derived', {}).values())
    tot = collections.Counter(); bad = []; cfiles = set()
    for pr in PD:
        new = f'{W2}/trees/{TAG}/{pr}'; old = f'{WORK}/trees/final/{pr}'
        # a tree or a project directory that is a symbolic link would be followed: each must be a directory of its own
        links = [p_ for p_ in (os.path.dirname(old), old, os.path.dirname(new), new) if os.path.islink(p_)]
        if links: bad.append((pr, 'a symbolic link: ' + links[0])); continue
        mo, mn = F['modmap'].get(pr, {}), mp['modmap'].get(pr, {})
        pairs = {}
        for b in set(mo) | set(mn):
            pairs[mo.get(b, b).replace('.', '/') + '.lean'] = mn.get(b, mo.get(b, b)).replace('.', '/') + '.lean'
        seen = set(); nold = 0
        for root, ds, fs in os.walk(old, onerror=_stop):
            for x_ in ds + fs:
                if os.path.islink(os.path.join(root, x_)): raise SystemExit('a symbolic link in a tree that is compared: ' + os.path.join(root, x_))
            for f in fs:
                if not f.endswith('.lean'): continue
                nold += 1
                ro = os.path.relpath(os.path.join(root, f), old); rn = pairs.get(ro, ro)
                if rn in seen: bad.append((pr, ro, 'a second file of the published tree goes to ' + rn)); continue
                seen.add(rn)
                pn = os.path.join(new, rn)
                if not os.path.exists(pn): bad.append((pr, ro, 'missing in the new tree as ' + rn)); continue
                a = open(os.path.join(old, ro), encoding='utf-8', newline='').read(); b = open(pn, encoding='utf-8', newline='').read()
                tot['files'] += 1
                if rn != ro: tot['files renamed'] += 1
                if a == b: continue
                tot['files changed'] += 1
                la = a.split('\n'); lb = b.split('\n')
                if len(la) != len(lb): bad.append((pr, ro, f'line count {len(la)} -> {len(lb)}')); continue
                try: ca = cut_lines(a); cb = cut_lines(b)
                except Unsupported as e: bad.append((pr, ro, str(e))); continue
                ma = mb_ = None; oa = ob = 0                # comment masks, made only for a file with a line in question
                for i, (x, y) in enumerate(zip(la, lb)):
                    if x == y: continue
                    tot['lines changed'] += 1
                    why = pair_problem(ca[i], cb[i], RECORDED)
                    if not why: tot['keywords as names, by a recorded renaming'] += sum(u != v and (u in KEYWORDS or v in KEYWORDS) for u, v in zip(ca[i][0], cb[i][0]))
                    if why and notation_renamed(ca[i], cb[i], NOTATION):
                        tot['declarations of a renamed notation'] += 1; continue      # its name is the string of its declaration
                    if why and reindented(la, lb, i, RECORDED):
                        tot['lines moved right with the tactic block they continue'] += 1; continue
                    if why and moved_left(la, lb, i, RECORDED):
                        tot['lines moved left with the tactic block they continue'] += 1; continue
                    if why:
                        if ma is None:
                            ma = comment_mask(a); mb_ = comment_mask(b); sa = [0]; sb = [0]
                            for l_ in la: sa.append(sa[-1] + len(l_) + 1)
                            for l_ in lb: sb.append(sb[-1] + len(l_) + 1)
                        if renamed_in_comment(x, y, ma[sa[i]:sa[i] + len(x)], mb_[sb[i]:sb[i] + len(y)], PAIRS, RECORDED):
                            tot['lines with a renamed declaration cited in a comment'] += 1; cfiles.add((pr, ro)); continue
                    if why: bad.append((pr, ro, i + 1, why, x[:120], y[:120]))
                    else: tot['names changed'] += sum(u != v for u, v in zip(ca[i][0], cb[i][0]))
        if not os.path.isdir(old) or not os.path.isdir(new) or nold == 0: bad.append((pr, 'a tree is missing or has no Lean file'))
        extra = 0
        for root, ds, fs in os.walk(new, onerror=_stop):
            for x_ in ds + fs:
                if os.path.islink(os.path.join(root, x_)): raise SystemExit('a symbolic link in a tree that is compared: ' + os.path.join(root, x_))
            for f in fs:
                if f.endswith('.lean') and os.path.relpath(os.path.join(root, f), new) not in seen: extra += 1
        if extra: bad.append((pr, 'extra files', extra))
    if tot['files'] == 0: bad.append(('no file was compared',))
    if cfiles: tot['files with such a comment'] = len(cfiles)
    print(dict(tot)); print('problems:', len(bad))
    for x in bad[:25]: print('  ', x)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
