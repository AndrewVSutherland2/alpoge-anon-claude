# Naming review: three names that follow a renamed declaration (packet d-01)

You are reviewing 3 names in a large Lean 4 development: formal proofs of results in Diophantine geometry and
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

Those words were reviewed on 17 December 2026: every declaration carrying one of them was read and either
renamed or confirmed (table `names/renames.tsv`, basis `Inherited word, renamed` or `Inherited word, kept`).

**This packet is about the names that review did not read.** Every item below has a *machine-made* name: a
program built it from the names occurring in one declaration's signature, from the namespace it sits in, or
copied it from a parallel file. Each of these names **mentions** a published result or notion (abc, Roth, Ridout,
Szpiro, Lang, Vojta, Mordell, Faltings, Siegel, Artin L-series, Dedekind zeta, Zilber–Pink, ...) or one of the
edition's identified words (`SubmoduleSystem`, `comapSubmodule`, `RelativeInequalityAt`, `IsomorphicImpl`, ...).
Many of the mentions are empty: project 14 lives in a namespace `ArtinLSeries`, so the program called hundreds
of its declarations `artinLSeries_N` whatever they are, and the code behind `submoduleSystem` is a short word
the author also used for unrelated variables. Real examples:

- `artinLSeries_8 (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉`
- `arithmeticRoth_23 (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)`
- `isomorphicImpl`, on lemmas concluding `A' = B'` (the word was written for isomorphism of abelian varieties)

## What to decide, item by item

Read the item's Lean code and decide whether what its name **mentions** is TRUE of it.

**The rule.** A name may mention a published result, a notion or an identified word only if the item is *about*
it:

- it states or proves that result, or a named part, case or step of it whose statement visibly concerns it; or
- it is a definition, bound, identity or lemma about that very object, which then occurs in its statement: a
  property of Artin L-series, of the Dedekind zeta function, of the height `AbcStatement.ht`, of a
  `SubmoduleSystem`, of Siegel's upper half space.

It is NOT enough that the item merely lies in a namespace, project, directory or file called after the result,
or that it is used somewhere in the proof of the result. Nor is a hypothesis that only restricts a variable to
the object (`τ` in Siegel's upper half space, `K` a number field) enough: ask what the *conclusion* or the
defined thing is about. A numerical constant, a carry digit, a set of monomials, an inequality between
constants or a statement about theta functions is named for what it is.

- **Keep** (return the current name unchanged as `new_name`) when the mention is justified in this sense. Then
  leave the name exactly as it is, however bland the rest of it may be: numbers and suffixes such as `_12`,
  `Condition`, `Identity`, `Impl` are not your concern, and you do not rename for style.
- **Rename** when the mention is not justified. Propose a name from what the Lean code says, by the conventions
  below. Never build the new name from the misleading word.

A suffix `Impl` on a word taken from the published statements only marks an internal counterpart of a published
definition; `SiegelImpl τ`, for instance, is the predicate "τ lies in Siegel's upper half space".

Parallel copies (the same statement in another namespace or project) must get the same decision and the same
name; items are listed file by file, and a copy may sit in another packet, so name an item by what it states,
in the vocabulary of the names already chosen (below), not by an ad hoc phrase.

Each item says what its name mentions. For an identified word, the section "The identified words in this packet"
says what the word was written for and what it is called in the tree now.

When in doubt whether a word fits, read what the item is used for (`grep -rn` in the same project's `src`).
Most items are short. Namespaces need a look at their main files.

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

Write exactly one file: `/home/claude/grh/levent/rename2/fout/d-01.tsv` (tab-separated, with this header line and one row per item):

```
key	new_name	confidence	reason
```

Use each `key` exactly as given in the item list (they are also listed, one per line, in
`/home/claude/grh/levent/rename2/fpackets/d-01.keys`). `new_name` is the last component only. No tabs or newlines inside a field.

When you are done, reply with a short summary: how many kept and how many renamed, counts of high/medium/low, any item you believe is mis-scoped, and anything about the
mathematics that whoever reviews the names should know.


## The items

These three names were made by a program from an earlier machine-made name, by replacing the word of a declaration that the review had renamed. Read each as any other machine-made name. The key is only a label here; the declaration is the one at the file and line given.

### `columnImageEqComapSubmodule` (theorem)

- key: `decl:ArithmeticProofFramework.MapDegreeDefects.columnImageEqComapSubmodule`
- file: `/home/claude/grh/levent/rename2/wt/projects/05-szpiro-fueter-polya-faltings-cosets/src/P/Framework/ArakelovDegreeBounds/MapDegreeDefects/ArithmeticCondition.lean`, line 134
- the name mentions the reviewed word `comapSubmodule` (written for one identified declaration)
- The same theorem is in most of the projects (at another line in projects 14 and 15). Its name was `scalarColumnImageEqComapSubmodule`; the review renamed the declaration it refers to from `scalarColumnImage` to `columnImage`, and a program carried that over. The part `ComapSubmodule` has not been read by anyone. For other declarations the review replaced `comapSubmodule` by `comap` where the statement is about `Sub.comap`, and kept it in seven places.

### `artinLSeriesComap` (theorem)

- key: `decl:ArtinLSeries.FamilyOperations.artinLSeriesComap`
- file: `/home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src/P/ResidueBoxFamilies/FamilyOperations/LeUnderIndexRegrouping.lean`, line 36
- the name mentions the published result Artin L-series (`artinLSeries`, a machine-made word)
- Project 14 only. Its name was `artinLSeriesComapSubmodule`; the review renamed the declaration it refers to from `comapSubmodule` to `comap`, and a program carried that over. The part `artinLSeries` has not been read by anyone.

### `directSumRowCoordinates` (theorem)

- key: `decl:ArithmeticProofFramework.ScalarRestriction.directSumRowCoordinates`
- file: `/home/claude/grh/levent/rename2/wt/projects/14-l-function-zeros/src/P/IntegralSubmoduleSystems/ScalarRestriction/ArithmeticActionUncurryEquiv.lean`, line 76
- the name mentions the reviewed word `directSumSubmodules` (written for one identified declaration, since renamed `directSum`)
- Projects 14 and 15. Its name was `directSumSubmodulesRowCoordinates`; the review renamed the declaration it refers to from `directSumSubmodules` to `directSum`, and a program carried that over. Whether the resulting name is true of the theorem has not been read by anyone.

