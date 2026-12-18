# Second check of a naming review, third pass: packet {PID}

A readable edition of a large Lean 4 development (formal proofs in Diophantine geometry and analytic number theory by
L. Alpöge and collaborators) is published. The authors released the source with every identifier word replaced by a
code; a code stands for a *spelling*, and the readable edition replaced each code by ONE word everywhere. Most of those
words were made by a program from one place where the code occurs, so a word can be true of the declaration it was
made for and false of another declaration with the same code. An outside reviewer listed names it found false or
misleading, each with an objection and usually a proposed name. A first reader then read the Lean code of each listed
item and decided either to **keep** the present name or to **rename** the item, and wrote a description.

**Your job is to check each of these {N} decisions independently against the Lean source**: the decision, the name and
the description. The names will be published and cited. Earlier checks of this kind found many descriptions wrong or
imprecise (a hypothesis left out, "exactly" where the source has "at most", a stronger or weaker statement than the
Lean one), and some names that were themselves false. Assume nothing until you have read the code. The outside
reviewer's objection and proposal are shown for information; the reviewer did not compile anything and can be wrong.

## What to check for each item

1. **The decision.** A name is *false* when it asserts something the code does not say or names an object that does
   not occur (`…EqZero` for a statement about an imaginary part or for something nonzero, `…Identity` for an
   inclusion, a name built on an ideal sheaf for an inequality between real numbers, `Computable…` where nothing is
   computed), and *misleading* when a reader who knows the subject would expect a different statement or object.
   Such a name must be replaced. A name that is true stays **exactly as it is**, however bland, numbered or padded
   (`_12`, `Condition`, `Identity`, `Impl`, `InProof`, `Theory`): this pass removes false names, it does not polish
   plain ones. A name that only places the item in a subject it really belongs to (a lemma about `AbcStatement.ht`
   called `abcStatementBound_14`) is vague, not false, and stays. So: a kept name that is false should have been
   renamed, and a renamed item whose old name was true should have been kept.
2. **The name** of a renamed item. It must state what the Lean code is, without attaching a classical name the code
   does not visibly bear, and follow Mathlib's conventions: `UpperCamelCase` for structures, classes, inductive types,
   type-valued definitions, `Prop`-valued definitions and predicates, and namespaces; `lowerCamelCase` for definitions
   that return data and for data fields; `snake_case` statement names for theorems, lemmas and proof-valued fields.
   ASCII letters, digits, `_` and `'` only. No numeric suffix and no `Impl`/`InProof`/`Data`/`Condition`/`Theory`
   padding in a new name. It must not equal the name of another declaration in the same namespace
   (`grep -n "\b<name>\b"` in the item's file), and no two items of one namespace may get the same name. Do not
   replace a good name by one you merely prefer: propose another name only where the given one is false,
   misleading, breaks a convention, clashes, or must be aligned (rulings below).
3. **The description.** One or two sentences that are true of the code as written: hypotheses included whenever
   leaving them out would make the sentence false; "at most", "at least", "some", "every" as the source has them.
   It describes the declaration and nothing else (not the reviewer, the old name or this review). Prefer saying
   less to saying something unverified.

## Rulings

1. **One name per object.** The first readers worked on separate packets and did not see each other's choices. Items
   here are sorted by namespace, so related items sit together. The same statement in another namespace or project,
   or a definition and the lemmas named after it, must end with one vocabulary: where the first readers chose
   different words for the same object, settle one (the one that is true of every copy, in the vocabulary of the
   authors' plain words and published statements where there is one) and give it to all the items concerned
   (verdict `name` on the rows that change; say "aligned with <key>" in `note`).
2. **Published statements.** An item that is the internal counterpart of a definition or theorem of a published
   statement file (it is proved equal to it, often by `rfl`, in a `Statements/…` file) takes the authors' spelling
   there. Names that are the authors' published spellings are kept whatever the objection.
3. **A new name must not be built on a false word.** If a new name uses the old word of another item that this pass
   replaces, or a machine-made word that is plainly not true of the thing, say so and give a name that does not.
4. **Dot notation.** If a definition is renamed and a namespace of the same name holds its lemmas (so that
   `x.lemma` works), the namespace must get the same new name; check that the packet does this where both are items,
   and say in `note` when the namespace is not an item.

## How to read the source

The tree is `/home/claude/grh/levent/rename2/wt` (read-only for you: no edits, no `git`, no `lake`, no `lean`). Each
item gives an absolute file path and lines. Read the declaration itself, and follow the names in its statement to
their definitions where needed (`grep -rn` in the same project's `src`; `sed -n 'A,Bp' file`). Do not print whole
large files. The tree shows the names as they are now, before this pass.

## What to write

One file, `{OUT}`: tab-separated, header line exactly

```
key	verdict	name	description	note
```

then one row for each key of `{KEYS}` and no other rows.

- `verdict`: `ok` (decision, name and description all stand); `description` (decision and name stand, the description
  is corrected); `name` (you give another final name: also for a kept item that must be renamed and for a renamed
  item that must be kept, where `name` is then the present name); `unsure` (you cannot settle it from the source: say
  why in `note`).
- `name`: the final name as a last component only, matching `^[A-Za-z_][A-Za-z0-9_']*$`; for `ok` and `description`
  exactly the first reader's name.
- `description`: the description to publish (corrected, or the first reader's unchanged).
- `note`: what you changed and why, alignments, clashes, risks for the build; or empty.

No tabs or newlines inside a field. Never delete any file anywhere. Write no other file.

