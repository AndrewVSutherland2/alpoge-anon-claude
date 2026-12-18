# Second check of a naming review: packet c-68 (three namespaces of proof files)

A readable edition of a large Lean 4 development (formal proofs in Diophantine geometry and analytic number theory by
L. Alpöge and collaborators) is published. The authors released the source with every identifier word replaced by a
code, and the readable edition replaced each code by one word. A review went through the names that mention a
published result or one of the edition's identified words; a first reader decided for each item whether to keep the
name or to rename it, and wrote a one-line description. A second reader checks each decision, name and description
independently against the Lean source. You are that second reader for the three items below.

## What is special about these three items

Each of the three is a **namespace of a proof file**: a file `Statements/<Statement>Proved<Suffix>.lean` whose
theorems show that the definitions of a published statement agree with those of the development, that the statement
equals the type of the proof, and that the statement is proved.

The first reader proposed to rename each of them. **Those proposals were not adopted**: the review does not change
proof files or the names of their theorems, so all three namespaces **keep their names**. That is settled and is not
yours to check. The first reader's descriptions, however, were written to go with the proposed new names, and nobody
has checked them against the source.

**Your job: check each description against the Lean source, as the description of the namespace under the name it
keeps.** It will be published in a table beside the kept name, the row marked "name kept". So:

* every statement in it must be true of the file as written: which definitions are shown to agree, what equals what,
  which statements are proved and with which constants (read the numbers and names in the source; "the statement
  equals the type of the proof" is right only if that is what the theorem says);
* it must not argue for, or refer to, a name the namespace does not have (the proposed new name, or "named like"
  another namespace), and it must not say that the kept name is wrong; it describes the contents;
* one or two sentences; hypotheses included whenever leaving them out would make a sentence false; prefer saying
  less to saying something unverified.

## How to read the source

The tree is `/home/claude/grh/levent/rename2/wt` (read-only for you: no edits, no `git`, no `lake`, no `lean`).
Read each file whole (they are short) and follow the names in the theorems to their definitions where you need them
(`grep -rn` in the same project's `src`).

## What to write

One file, `/home/claude/grh/levent/rename2/out/c-68.tsv`: tab-separated, header line exactly
`key	verdict	name	description	note` (five names separated by tabs), then one row for each of the three keys and no
other rows.

* `verdict`: `ok` if the description can be published as it stands beside the kept name; `description` if you
  rewrite it; `unsure` if you cannot settle it from the source (say why in `note`). Do not use `name`.
* `name`: the kept name, exactly as given below.
* `description`: the description to publish (your corrected one, or the first reader's unchanged for `ok`).
* `note`: what you changed and why, or empty.

No tabs or newlines inside a field. Never delete any file anywhere. Write no other file.

## Items

### 1. `ns:definitionsAgreeSerreUniformity`

* kept name: `definitionsAgreeSerreUniformity`
* file: `/home/claude/grh/levent/rename2/wt/projects/07-polynomial-values/src/Statements/SerreUniformityQuestionProvedWD.lean`
* first reader's description (written for a proposed new name `SerreUniformityQuestionProofWD`, not adopted):
  "Proof file for the published SerreUniformityQuestion statement WD: definitions agree, the statement equals the
  type of the proof, and SerreUniformityRatAbove (2^2^161) is proved. Named like its siblings
  SerreUniformityQuestionProofWB and WC."

### 2. `ns:definitionsAgree`

* kept name: `definitionsAgree`
* file: `/home/claude/grh/levent/rename2/wt/projects/06-vojta/src/Statements/SerreUniformityQuestionProvedWA.lean`
* first reader's description (written for a proposed new name `SerreUniformityQuestionProofWA`, not adopted):
  "Proof file for the published SerreUniformityQuestion statement WA: definitions agree, statement equals proof
  type, and LargeImageAbove (2^2^2^20) is proved from the uniform large-image theorem. Named like
  SerreUniformityQuestionProofWB and WC."

### 3. `ns:szpiroConjectureAbcStatement`

* kept name: `szpiroConjectureAbcStatement`
* file: `/home/claude/grh/levent/rename2/wt/projects/05-szpiro-fueter-polya-faltings-cosets/src/Statements/SzpiroConjectureProvedA.lean`
* first reader's description (written for a proposed new name `SzpiroConjectureProofA`, not adopted):
  "Proof file for the published SzpiroConjecture statement A: definitions agree, statement equals proof type, and
  OverField and ConstantComputable are proved. Not about the abc statement (AbcStatement.tower is only one of the
  compared definitions)."
