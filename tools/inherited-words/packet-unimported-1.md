# Naming review: packet h-40: six declarations in files that no proof imports

You are reviewing 6 names in a large Lean 4 development: formal proofs of results in Diophantine geometry and
analytic number theory (abc, Roth, Vojta, Mordell-type bounds, ERH, ...) by L. Alpöge and collaborators, published
in a readable edition. The work is local reading and writing one TSV file. Nothing here is urgent or adversarial;
accuracy matters far more than speed, because these names are published and people cite them.

## The defect you are repairing

The authors released the source with every identifier word replaced by a code (`w911996`). A code stands for a
*spelling*, not for a declaration: the author used the same short word in many unrelated namespaces, and all of
them got the same code. The readable edition replaced each code by ONE word, everywhere. For most codes the word
is a bland machine-made guess. But some words were written for one particular declaration (a reviewer named it,
or the word was taken from the published statements, or a machine built it from one declaration's signature), and
every other declaration with the same code now carries that word too, whether or not it has anything to do with
it. Real examples from the published tree:

- `abc_and_logarithmicRadicalBound` is the abc theorem in one place, and in ten others a ring of integers
  `{a | w a ≤ 1}` or an integral closure.
- `statement_eq_proof_type` is, in the proof files, "the published statement equals the type of the proof"; it is
  also the name of 48 unrelated theorems such as `(a : T x = T y) (b : r x = r y) : x = y`.
- `ContainsSpecialLinearImpl` comes from the published predicate "the Galois image contains SL₂"; it also names
  27 unrelated propositions, one of them `65536 ≤ M`.

The declaration a word was written for was usually given its own final name in December, so it may no longer be
among the carriers you see. Each word below is listed with every declaration, structure, namespace or structure
field that still carries it.

## What to decide, item by item

Read the item's Lean code and decide whether the word is TRUE of it.

- **Keep** (return the current word unchanged as `new_name`) when the word describes the item correctly: it is the
  declaration the word was written for, a parallel copy of it in another setting, or the word is simply an accurate
  description (the author did reuse honest generic words such as "count", "height" or "Siegel"). A suffix `Impl`
  on a word taken from the published statements only marks an internal counterpart; do not rename an item merely
  to remove `Impl`. Do not rename for style.
- **Rename** when the word says something that is false of the item or has nothing to do with it. Then propose a
  name from what the Lean code says, by the conventions below. Never build the new name from the misleading word.

- **Machine-made words** (the heading of the word says so) are built from the names that occur in one
  declaration's signature: `abcStatementLeLog` for an inequality `AbcStatement.ht … ≤ log …`, or
  `ArithmeticRothCondition` for a condition in the namespace `Arithmetic.Roth`. Such a word is true of an item when
  the published names inside it really are what the item is about; keep it then, however bland it is. Rename it
  only where it points at a published result, definition or namespace that the item has nothing to do with (for
  example `szpiroCount` on a definition that is, by `rfl`, the Erdős–Szemerédi statement).

When in doubt whether a word fits, read what the item is used for (`grep -rn` in the same project's `src`).
Most items are short. Namespaces need a look at their main files.

Some items carry a **proposal from an outside contributor** (name and description). It is a suggestion from
someone who read the code; check it against the code, and adopt it, adapt it or replace it as you judge best. It
has no authority. Some items say a reader **kept the name in December**; confirm or correct that.

## What is authentic

1. Anything from Mathlib, Lean core or Batteries.
2. **Plain words**: words the release never coded. They are the author's own (mostly short field and variable
   names such as `mass`, `act`, `chain`, `pl`, `res`, `deg`, `step`, `rel`, `Sub`, `F`, `M`, `Flat`, `lift`).
   Treat them as evidence of what the author meant. To test words:
   `python3 /home/claude/grh/levent/rename/tool/isplain.py word1 word2 Some.Qualified.name`
3. The **names chosen in December**: `/home/claude/grh/levent/rename2/wt/names/renames.tsv` (5,106 rows; columns
   `release_name`, `kind`, `name`, `qualified_name`, `basis`, `confidence`, `differs_between_projects`,
   `description`). These were chosen by readers and reviewed; the tree shows them. Do not read the table whole:
   look names up as you meet them, e.g. `grep -P "\tSome\.Qualified\.Name\t" renames.tsv` or `grep -w Word`.
   Use that vocabulary consistently (`rank`, `L2Filtration`, `ArithmeticGaussianGeometry`, `GaussianGeometry`,
   `PartitionPath`, ...). Rows with basis `Published statements` are the author's own published words.
4. The published statements, plain text by the author: `/home/claude/grh/levent/rename2/wt/statements/*.lean`.

Every other coded word in the tree is machine-made and may be wrong in the same way; do not rely on the names of
the declarations you meet while reading.

## The source

Read-only tree: `/home/claude/grh/levent/rename2/wt/projects/<project>/src/...`. Each item gives an absolute file
path and line range. Read as much surrounding code as you need, but by line range (`sed -n 'A,Bp' file`) or with
grep; do not print whole large files or directories. **Do not modify anything under
`/home/claude/grh/levent/rename2/wt`, do not run `git`, `lake` or `lean`, and write nothing except your one output
file.**

## Naming conventions (Mathlib's)

- `UpperCamelCase`: structures, classes, inductive types, type-valued definitions, `Prop`-valued definitions and
  predicates (`IsAdmissible`, `HasGaussianChainLaw`), and namespaces.
- `lowerCamelCase`: definitions that return data (numbers, sets, subrings, functions, elements), and data fields.
- `snake_case`: theorems and proof-valued fields, spelled from the statement the Mathlib way (`rank_bot`,
  `map_le_of_injective`, `dist_sq_eq_integral_sq_sub`), with the names of the objects involved in
  `lowerCamelCase` inside (`localImageDefect_mul_le`).
- Short and specific beats long and exhaustive: aim for under 40 characters. ASCII letters, digits and `_` only.
  No numeric suffixes, no `Impl`/`InProof`/`Data`/`Condition`/`Theory` padding in a new name.
- A name is the last component only. The namespace stays as it is unless it is itself an item.
- Two items in the same namespace must not get the same name, and a new name must not equal the name of another
  declaration already in that namespace (`grep -n "\b<name>\b"` in the item's file is a quick check). Directly
  inside a large namespace prefer a specific name, so that it does not shadow a Mathlib name used there.
- Items that carry the same word and are the same notion in different settings should get the same new word;
  different words only if the contents really differ.
- A private declaration is named like any other.

## Honesty about uncertainty

Give every item a confidence: `high` (you read the definition and the name states what it is), `medium` (right as
far as it goes, but there is content you could not pin down), `low` (best descriptive guess; say what is unclear).
A plain descriptive name you are sure of is better than an evocative one you are not. Do not attach a classical
name (Arakelov, Néron, Weil, Faltings, ...) unless the code visibly is that object.

## The reason column

One or two sentences stating the mathematical content, true of the code as written, for example:

- "Subring `{a | w a ≤ 1}` of a number field cut out by a finite place `w`."
- "If two points have the same image under `T` and the same `r`, they are equal."

For an item you keep, say in a few words why the word fits ("Siegel upper half space: symmetric matrices with
positive definite imaginary part."). This text is shown to readers as the description of the declaration.

## Output

Write exactly one file: `/home/claude/grh/levent/rename2/fout/h-40.tsv` (tab-separated, with this header line and one row per item):

```
key	new_name	confidence	reason	file_decision	new_file_name
```

`file_decision` and `new_file_name` are explained under "The file names" below.

Use each `key` exactly as given in the item list (they are also listed, one per line, in
`/home/claude/grh/levent/rename2/fpackets/h-40.keys`). `new_name` is the last component only. No tabs or newlines inside a field.

When you are done, reply with a short summary: how many kept and how many renamed, counts of high/medium/low, any
word whose every carrier you kept or renamed alike, any item you believe is mis-scoped, and anything about the
mathematics that whoever reviews the names should know.

## These six items

Project 14 (`14-l-function-zeros`) has 117 library files that no proof file imports: they compile, but none of the
published theorems depends on them, so their declarations were in no index and were not reviewed in December. Six
declarations in them have a machine-made name built on one of the reviewed words. Decide each as described above.
The proposals from an outside contributor and the December notes mentioned above do not exist for these items.
A reference to such a declaration from another file can be found with `grep -rn "<name>" /home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src`.

## The file names

Five of the six files are named after the declaration (`ArtinLSeries.lean`, `AbcAndLogarithmicRadicalBoundIff.lean`, ...).
For each item also decide the file's name: `file_decision` is `keep` or `rename`, and `new_file_name` is the file name
without `.lean` (for `keep`, the present name exactly). A file is named after its main declaration (the last component
of the name in UpperCamelCase, ASCII letters and digits, no trailing number) when that name states what the file holds;
otherwise give a short descriptive UpperCamelCase name (2 to 5 words, at most 40 characters). It must differ, ignoring
case, from the other files of the same directory (`ls` the directory). Keep the present file name when it is true of the
file; rename it when it says something false of the file or you rename the declaration it is named after.

## Items

### `artinLSeries_48` (theorem)

- key: `unimported:ArtinLFunctions/ArtinHolomorphy/ArtinLSeries:artinLSeries_48`
- file: `/home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/ArtinLSeries.lean`, line 8 (12 lines in the file)
- built on the reviewed word `artinLSeries`
- declaration line: `theorem artinLSeries_48 (h : ArtinLSeries.NumberFieldDifferentiableCondition_3) : ArtinLSeries.NumberFieldCondition_25 :=`

### `artinLSeriesClosed` (theorem)

- key: `unimported:ArtinLFunctions/ArtinHolomorphy/ArtinLSeriesClosed:artinLSeriesClosed`
- file: `/home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/ArtinLSeriesClosed.lean`, line 6 (10 lines in the file)
- built on the reviewed word `artinLSeries`
- declaration line: `theorem artinLSeriesClosed : NumberFieldIsGaloisCondition_39 :=`

### `deductionArtinLSeries` (theorem)

- key: `unimported:ArtinLFunctions/ArtinHolomorphy/DeductionArtinLSeries:deductionArtinLSeries`
- file: `/home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/DeductionArtinLSeries.lean`, line 6 (10 lines in the file)
- built on the reviewed word `artinLSeries`
- declaration line: `theorem deductionArtinLSeries : NumberFieldCondition_25 :=`

### `artinLSeriesUniv` (theorem)

- key: `unimported:ArtinLFunctions/GaloisRepresentations/ArtinLSeriesUniv:artinLSeriesUniv`
- file: `/home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src/P/ArtinLFunctions/GaloisRepresentations/ArtinLSeriesUniv.lean`, line 16 (28 lines in the file)
- built on the reviewed word `artinLSeries`
- declaration line: `theorem artinLSeriesUniv {φ φ' : (L ≃ₐ[K] L) → ℂ} {m m' : ℕ} {f g : ℂ → ℂ} (hf : DifferentiableExpCondition_5 φ m f)`

### `isomorphicImpl_2` (def)

- key: `unimported:ArtinLFunctions/GaloisRepresentations/Isomorphic:isomorphicImpl_2`
- file: `/home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src/P/ArtinLFunctions/GaloisRepresentations/Isomorphic.lean`, line 72 (114 lines in the file)
- built on the reviewed word `IsomorphicImpl`
- declaration line: `def isomorphicImpl_2 : ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants ≃ₗ[ℂ]`

### `abcAndLogarithmicRadicalBoundIff_2` (theorem)

- key: `unimported:ClassFieldTheory/KummerIndexBounds/AbcAndLogarithmicRadicalBoundIff:abcAndLogarithmicRadicalBoundIff_2`
- file: `/home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/AbcAndLogarithmicRadicalBoundIff.lean`, line 15 (37 lines in the file)
- built on the reviewed word `abc_and_logarithmicRadicalBound`
- declaration line: `theorem abcAndLogarithmicRadicalBoundIff_2 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :`

