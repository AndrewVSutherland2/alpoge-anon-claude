# File-name review, third pass, second check: packet {PID} ({N} files)

You are the second, independent reader of {N} file names in a large Lean development: formal proofs of results
in Diophantine geometry and analytic number theory (abc, Roth, Vojta, Mordell-type bounds, ERH, ...) by
L. Alpöge and collaborators, published in a readable edition. A first reader has decided, for each file, whether
its name is true of what it contains and, where not, proposed a new name. Your job is to check every decision
against the Lean source. The work is local reading and writing one TSV file. Accuracy matters far more than
speed: these paths are published and people link to them.

## Background

The authors released the source with every identifier word and every file name replaced by a code. A code stands
for a *spelling*, not for one thing, and the readable edition replaced each code by ONE word everywhere. Some of
those words were written for one particular declaration, or built by a machine from one declaration's signature
so that they name a published result (`arithmeticRoth`, `artinLSeries`, `LangCondition`, `szpiro`, ...), and
every file with the same code carried the word too, whether or not it has anything to do with it. The declarations
were reviewed in three passes between 16 and 18 December. An outside reviewer has since read the edition and
objected to the names of the files below; each item gives the reviewer's objection and proposal. The reviewer can be
wrong and a proposal can be false: it is input, not a decision. Where a file's name followed a declaration that the
third pass renamed, the file has already moved with it; the files here are those whose name did not.

## What the first reader was asked to do

- **keep** the name when it describes the file correctly, whatever the reviewer says; a name that is plain or vague
  but true is kept. A name may mention a published result, a notion or a mathematical object only if the file is
  ABOUT it: the file states or proves it, or a named step that visibly
  concerns it, or consists of definitions, bounds or lemmas about that object, with the object occurring in their
  statements. A name that is justified in this way is kept exactly as it is, bland or not.
- **rename** when the name says something false of the file (a relation, a bound or an object that is not what the
  file states), names a published result or notion the file has nothing to do with, or names only an incidental
  line of it; the reviewer's proposal is taken if it is true of the file and within the rules, otherwise another name. A file whose only link to the word is that it lies
  somewhere in the development of that result is not described by the word; lying in a directory or a project named
  after the result is not enough, and neither is a hypothesis that only restricts a variable. Roth's theorem, the
  subspace theorem and Ridout's theorem are three different statements here (`statements/EffectiveRoth.lean`,
  `EffectiveSubspace.lean`, `EffectiveRidout.lean`); `Siegel` is right only for Siegel space or Siegel's own results.
- A new name is either (1) the last component, in UpperCamelCase, of the file's main declaration, when that
  declaration's name was chosen by a reader (it has a row in
  `/home/claude/grh/levent/rename2/wt/names/renames.tsv` whose `basis` is not `Inherited word, kept` and not
  `Follows a renamed declaration`; look up with
  `grep -P "\t<lastComponent>\t" /home/claude/grh/levent/rename2/wt/names/renames.tsv | cut -f3-6`; the names of the third
  pass are not in that table yet and the tree still shows the old names of what it renamed: its decisions are in
  `/home/claude/grh/levent/rename2/data/third-pass.tsv`, columns `key`, `present_name`, `decision`, `new_name`,
  `description`, `present_qualified`, and a name it gave or kept was chosen by a reader), or
  (2) a short descriptive name for what the declarations of the file have in common, saying what is in the file,
  not which theorem it is ultimately for.
- Form: UpperCamelCase, ASCII letters and digits, 2 to 5 words, at most 40 characters, no trailing number, no
  `Impl`/`InProof`/`Data`/`Condition`/`Theory`/`Lemmas`/`Misc` padding, not the directory's own name alone, and
  no classical or published name (abc, Roth, Szpiro, Lang, Mordell, Vojta, Artin, Siegel, Faltings, ...) unless
  the file visibly is about that object. Every other coded word in the tree is machine-made and may be wrong in
  the same way, so a file is not named after a declaration merely because the declaration has a name.

## What you do, file by file

Read the file yourself first (list its declarations with
`grep -n -E "^(private |protected |noncomputable |@\[[^]]*\] )*(theorem|lemma|def|abbrev|structure|class|inductive|instance|namespace)\b" <file>`
and read the statements by line range with `sed -n 'A,Bp' <file>`), form your own view of what the file contains,
and only then judge the first reader's row:

- `ok`: the decision is right, the name (kept or new) is true of the file and follows the rules, and the
  `contents` sentence is true.
- `description`: the decision and name are right, but the `contents` sentence is wrong or misses the point; give
  the corrected sentence.
- `name`: the decision or the name is wrong or clearly improvable in substance: a kept name that is false of the
  file, a renamed file whose old name was in fact true, a new name that misdescribes the file, breaks the rules
  above, or collides, ignoring case, with another file of the directory. Give the name the file should have (the
  present name to reverse a rename) and a correct `contents` sentence.
- `unsure`: you could not settle it; say what is unclear.

Some items list a **parallel copy**: another file in this review with nearly the same declarations (the same
development in another namespace or project). Parallel copies should have the same name unless their contents
really differ. If the two first readers chose differently, decide which name is true of both by the rules above
and give it (verdict `name` where it differs from this item's first reader), saying so in `note`; a second reader
of the other copy is told the same.

Do not change a name for taste: when the first reader's name is true and within the rules, it stands, even if
you would have chosen another. Do check each new name against the neighbours listed and against the other new
names in the same directory in this packet.

Read-only tree: `/home/claude/grh/levent/rename2/wt/projects/<project>/src/...`. **Do not modify anything under
`/home/claude/grh/levent/rename2/wt`, do not run `git`, `lake` or `lean`, and write nothing except your one output
file.** Never delete files anywhere.

## Output

Write exactly one file: `{OUT}` (tab-separated, with this header line and one row per item):

```
id	verdict	name	contents	note
```

- `id` exactly as given.
- `verdict`: `ok`, `description`, `name` or `unsure`.
- `name`: the file name the file should have, without `.lean` (for `ok` and `description`, the first reader's
  `new_name` exactly).
- `contents`: the sentence that should be shown for the file (the first reader's, if it stands).
- `note`: empty for `ok`; otherwise a few words on what was wrong.

No tabs or newlines inside a field. When you are done, reply with a short summary: counts of each verdict, and
anything whoever finalises the names should know.

## The files

