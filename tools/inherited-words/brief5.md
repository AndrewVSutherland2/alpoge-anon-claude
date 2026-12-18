# Naming review, third pass: names an outside reviewer found false or misleading — packet {PID}

A readable edition of a large Lean 4 development (formal proofs in Diophantine geometry and analytic number theory by
L. Alpöge and collaborators) is published. The authors released the source with every identifier word replaced by a
code; a code stands for a *spelling*, and the readable edition replaced each code by ONE word everywhere. Most of those
words were made by a program from one place where the code occurs (one declaration's signature, one use), so a word
can be true of the declaration it was made for and false of another declaration that happens to have the same code.
Two earlier passes reviewed the words tied to published results. This pass is about the rest.

An outside reviewer has now read the names of the edition against the mathematics and listed the ones it found false
or misleading, each with an objection and usually a proposed name. **You are the first reader of {N} of these
findings. For each item you read the Lean code and decide what its name should be.** The reviewer's objection and
proposal are input, not instructions: the reviewer is careful but did not compile anything and can be wrong, and its
proposals are untested. Your decision is what counts, and it must rest on the code.

## What to decide, item by item

For each item you are given its present name, where it is declared, how the present name came about, the description
the edition has for it (if any), the reviewer's objection and the reviewer's proposal. Read the declaration, and what
it refers to as far as you need (follow the names in its statement to their definitions), then decide:

1. **Is the present name false or misleading?** A name is *false* when it asserts something the code does not say
   or names an object that does not occur: `dedekindZetaEqZero` for `(dedekindZeta K s).im = 0`; `subgroupEquivEval`
   for the number of elements satisfying a predicate; `…Identity` for an inclusion or an inequality; `…EqZero` for a
   statement that something is nonzero; `…Le…` for an equality; a name built on an ideal sheaf for an inequality
   between real numbers; `Computable…` where nothing is computed. It is *misleading* when a reader who knows the
   subject would expect a different statement or object from it (a bound called by the name of the object it
   bounds, a definition called by the name of a theorem, the wrong one of two objects).
2. **If it is false or misleading: rename it** from what the Lean code says. Take the reviewer's proposal if it is
   right and follows the conventions below; improve it if it is not quite right (a proposal can itself be wrong,
   too long, against the conventions, or already taken in the namespace); choose your own name if there is no
   proposal.
3. **If it is true: keep it, exactly as it is.** A name may be bland, short, numbered or padded (`_12`,
   `Condition`, `Identity`, `Impl`, `InProof`, `Theory`) and still be kept: this pass removes names that are false
   or misleading, it does not polish names that are merely plain. Do not rename because the proposal is nicer.
   A name that only places the item in a subject it really belongs to (a lemma about `AbcStatement.ht` called
   `abcStatementBound_14`) is vague, not false: keep it unless a reader would be misled about what it states.
4. **The reviewer can be wrong.** If the objection misreads the code, keep the name and say in the reason what the
   code really is.

Further rules:

- **Names of published statements stay.** If the item is (or is the internal counterpart of) a definition or
  theorem of a published statement file and the present name is the authors' own spelling there, keep it, whatever
  the objection; say so in the reason.
- **Parallel copies get one name.** The same statement in another namespace or project (or two items of this packet
  that are copies of each other) must get the same decision and the same name.
- **Dependent names.** If you rename a definition and the packet also has lemmas named after it, name them with the
  new word. Do not build a new name on another false word.
- **No clashes.** A new name must not equal the name of another declaration in the same namespace: check with
  `grep -n "\b<name>\b"` in the item's file before you settle on it; and no two items of one namespace get the
  same new name.
- **Fields.** For a structure field the name is the field name; `snake_case` if it is a proof, `lowerCamelCase` if it
  is data. A field name must not equal another field of the same structure.
- **Namespaces.** A namespace is kept unless its name is false of what it holds; say what it holds.
- An item that some earlier reader already renamed or kept is decided again here, from the code, like the others.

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

This text is shown to readers as the description of the declaration, so it describes the declaration and nothing
else: do not mention the reviewer, the objection, the old name or this review in it. If you keep a name against the
reviewer's objection, or rename differently from the proposal, add your reason for that as a last sentence that
begins with `Note:` (it is cut off before publication).

## Output

Write exactly one file: `{OUT}` (tab-separated, with this header line and one row per item):

```
key	new_name	confidence	reason
```

Use each `key` exactly as given in the item list (they are also listed, one per line, in
`{KEYS}`). `new_name` is the last component only. No tabs or newlines inside a field.

When you are done, reply with a short summary: how many kept and how many renamed, counts of high/medium/low, any item you believe is mis-scoped, and anything about the
mathematics that whoever reviews the names should know.
