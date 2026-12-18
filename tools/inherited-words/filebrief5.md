# File-name review, third pass: packet {PID} ({N} files)

You are reviewing the names of {N} files in a large Lean development: formal proofs of results in Diophantine
geometry and analytic number theory (abc, Roth, Vojta, Mordell-type bounds, ERH, ...) by L. Alpöge and
collaborators, published in a readable edition. The work is local reading and writing one TSV file. Nothing here
is urgent or adversarial; accuracy matters far more than speed, because these paths are published and people
link to them.

## The defect you are repairing

The authors released the source with every identifier word and every file name replaced by a code (`w911996`). A
code stands for a *spelling*, not for one thing: the author used the same short word for many unrelated
declarations and files, and all of them got the same code. The readable edition replaced each code by ONE word,
everywhere. Some of those words were written for one particular declaration (a reviewer named it, or the word was
taken from the published statements), and some were built by a machine from the signature of one declaration and
name a published result (`arithmeticRoth`, `artinLSeries`, `LangCondition`, `szpiro`, ...). Every declaration and
every file with the same code carries the word too, whether or not it has anything to do with it.

The declarations have been reviewed in three passes (16 to 18 December 2026), and in this edition a file is
normally named after its main declaration. An outside reviewer has since read the edition and objected to the names
of the files in this packet: for each file the packet gives the reviewer's objection and the name the reviewer
proposed. The reviewer read carefully but can be wrong, and a proposal can itself be false or break the rules below:
it is input, not a decision. The declarations the reviewer objected to have just been read again (the third pass);
where a file's name followed a declaration that was renamed there, the file has already moved with it. The files
left for you are those whose name did not follow such a renaming. For each the packet also says what the third pass
decided for declarations of the file.

## What to decide, file by file

Read the file and decide whether its name is TRUE of what the file contains.

- **keep** when the name describes the file correctly, whatever the reviewer says. A name may mention a published
  result, a notion or a mathematical object only if the file is ABOUT it: the file states or proves it, or a named step that visibly
  concerns it, or consists of definitions, bounds or lemmas about that object, with the object occurring in their
  statements. A name that is justified in this way is kept exactly as it is, bland or not. Do not rename for style.
- **rename** when the name says something that is false of the file (a relation, a bound or an object that is not
  what the file states), names a published result or a notion the file has nothing to do with, or names only an
  incidental line of it. Take the reviewer's proposal if it is true of the file and within the rules below; otherwise
  give your own name from what the file contains. Never build the new name from the misleading word.

A name that is only plain or vague, but true, is kept: do not rename for style, and do not rename merely because the
reviewer would have chosen a more specific name.

A file whose only link to the word is that it lies somewhere in the development of that result (for example a
file of inequalities between numerical constants named `ArithmeticRoth`, in a directory of the subspace theorem)
is not described by the word: rename it after what it contains. Lying in a directory or a project named after the
result is not enough, and neither is a hypothesis that only restricts a variable. Roth's theorem, the subspace
theorem and Ridout's theorem are three different statements here (`statements/EffectiveRoth.lean`,
`EffectiveSubspace.lean`, `EffectiveRidout.lean`); `Siegel` is right only for Siegel space or Siegel's own results.

When several files of one directory carry the same word with numbers (`ArithmeticRoth`, `ArithmeticRoth2`, ...),
they are different files that happen to share a code word. Judge each on its own contents and, where you rename,
give each its own name.

## How to choose a new name

1. If the file has one main declaration (the structure, definition or theorem the rest of the file leads up to or
   hangs from) and that declaration's name was chosen by a reader, name the file after it: the last component of
   its name in UpperCamelCase (`heightOfSection_le` -> `HeightOfSectionLe`; a short name inside a structure may
   take the structure's name in front). A name was chosen by a reader exactly when it has a row in
   `/home/claude/grh/levent/rename2/wt/names/renames.tsv` whose `basis` is not `Inherited word, kept` and not
   `Follows a renamed declaration`; look it up with
   `grep -P "\t<lastComponent>\t" /home/claude/grh/levent/rename2/wt/names/renames.tsv | cut -f3-6`
   The names of the third pass are not in that table yet, and the tree you read still shows the old names of the
   declarations it renamed: its decisions are in `/home/claude/grh/levent/rename2/data/third-pass.tsv` (columns
   `key`, `present_name`, `decision`, `new_name`, `description`, `present_qualified`; look a word up with
   `grep -P "\tOldWord\t" /home/claude/grh/levent/rename2/data/third-pass.tsv | cut -f1,4-6`), and each item below
   lists those of its file. A name that the third pass gave or kept was chosen by a reader. Where a file is named
   after a declaration that the third pass renamed, use the NEW name.
   Every other coded word in the tree is machine-made and may be wrong in the same way as the file names here: do
   not name a file after a declaration merely because the declaration has a name.
2. Otherwise give a short descriptive name for what the declarations of the file have in common, in the
   vocabulary of the mathematics in the file and of the neighbouring files and the directory (for example
   `SubspaceConstantInequalities`, `HeightUnderInversion`, `MonomialSpanStability`). Say what is in the file, not
   which theorem it is ultimately for.
3. Form: UpperCamelCase, ASCII letters and digits only, starting with a capital letter, 2 to 5 words, at most 40
   characters, no trailing number, no `Impl`/`InProof`/`Data`/`Condition`/`Theory`/`Lemmas`/`Misc` padding. Do not
   repeat the directory's own name as the whole file name.
4. The name must differ, ignoring case, from every other file of the same directory (each item lists them) and
   from the other new names you give in that directory.
5. Do not attach a classical or published name (abc, Roth, Szpiro, Lang, Mordell, Vojta, Artin, Siegel, Faltings,
   Arakelov, ...) unless the file visibly is about that object.

## What is authentic

- Anything from Mathlib, Lean core or Batteries.
- **Plain words**: words the release never coded; they are the author's own (mostly short field and variable
  names). To test words: `python3 /home/claude/grh/levent/rename/tool/isplain.py word1 word2`.
- The names chosen by readers (see 1 above), and the published statements, plain text by the author:
  `/home/claude/grh/levent/rename2/wt/statements/*.lean`.
- Directory names were chosen by readers in December from the contents of the directories.

## The source

Read-only tree: `/home/claude/grh/levent/rename2/wt/projects/<project>/src/...`. Each item gives an absolute file
path. Read enough to know what the file is about: the declarations' statements matter, the proofs rarely do. Use
`grep -n -E "^(private |protected |noncomputable |@\[[^]]*\] )*(theorem|lemma|def|abbrev|structure|class|inductive|instance|namespace)\b" <file>`
to list the declarations, then read by line range (`sed -n 'A,Bp' <file>`); do not print whole large files.
**Do not modify anything under `/home/claude/grh/levent/rename2/wt`, do not run `git`, `lake` or `lean`, and write
nothing except your one output file.** Never delete files anywhere.

## Honesty about uncertainty

Give every file a confidence: `high` (you read the declarations and the name states what the file holds),
`medium` (right as far as it goes, but there is content you could not pin down), `low` (best descriptive guess;
say what is unclear). A plain descriptive name you are sure of is better than an evocative one you are not.

## Output

Write exactly one file: `{OUT}` (tab-separated, with this header line and one row per item):

```
id	decision	new_name	confidence	contents	reason
```

- `id` exactly as given (`M-001`, ...).
- `decision`: `keep` or `rename`.
- `new_name`: the new file name without `.lean`; for `keep`, the current name exactly as it is.
- `contents`: one sentence stating what the file contains, true of the code as written.
- `reason`: a few words on why the present name fits or does not.

No tabs or newlines inside a field. When you are done, reply with a short summary: how many kept and renamed,
counts of high/medium/low, and anything whoever reviews the names should know (for example a file whose main
declaration itself has a name that looks wrong: give its name and why, but do not rename declarations).

## The files

