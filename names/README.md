# Name tables

The tables in this directory record how the release's coded names became the names in [`projects/`](../projects/).
The chain has four steps: the release is rendered in the readable edition's words, the files are moved to a first
layout, the edits are made (see [`edits/EDITS.md`](../edits/EDITS.md)), and the final names and paths are applied
(steps 4 and 5 of “How this edition was made” in the [README](../README.md#how-this-edition-was-made) together: the
records in `occurrences/` hold their combined result).
[`tools/check_final.py`](../tools/check_final.py) runs the whole chain from the release and these tables and compares
the result with `projects/`, without building anything. All tables are tab-separated with a header line; a project
is named as in the release (`project-01`, …, `project-zeros`, `project-zilber-pink`), and
[`tools/projects.tsv`](../tools/projects.tsv) gives its directory in this repository.

**`identifiers.tsv`** (282,317 rows; step 1, the edition's words). Columns `original`, `readable`, `evidence`. The
readable edition's dictionary: each code of the release (`w701488`, `v832321`, …, and a few special codes
such as `E291425`) and the machine-made word that replaces it wherever it occurs inside an identifier (capitalised
where the code is). `evidence` says what the word was taken from (for example `signature`, `local role`,
`context`, `published equality`). Most of these words were inferred by machine, from a declaration's
signature or a variable's role; the names chosen deliberately are those in `renames.tsv`.

**`scoped.tsv`** (23 rows; step 1). Columns `project`, `module`, `original`, `readable`. Overrides of
`identifiers.tsv` for one project (`module` is `*`), for one release module in every project (`project` is `*`), or
for one module of one project. The 17 words that apply to project 12 alone were chosen for its four-term-equation
development and, like any dictionary word, replaced their codes everywhere in the project. Since step 5 they are
used only where they were read and found true: 17 declarations that project 12 shares with other projects, and the
local names that had these codes, are spelled in `projects/` as in the other projects (the difference is part of
the recorded replacements in `occurrences/`).

**`modules.tsv`** (100,345 rows; step 1). Columns `project`, `original`, `readable`, `evidence`. For each project,
each release module (`P.M00010`) and its module name in the readable edition. The edition named modules project by
project, so one release module can have different names here in different projects.

**`layout.tsv`** (38 rows; step 1). Columns `source_sha256`, `line`, `original_indent`, `readable_indent`. Lines whose
leading indentation the edition changes, because Lean's layout rules depend on columns and the renaming changes
the width of names: the release file is identified by the SHA-256 of its text, `line` counts from 1, and the
indentation changes from `original_indent` to `readable_indent` spaces.

**`directory-layout.tsv`** (39,494 rows; step 2, the first layout). Columns `edition`, `new`. Each module name of
the readable edition and the module it became in the first layout, made by
[`tools/cluster_all.py`](../tools/cluster_all.py) and [`tools/relayout.py`](../tools/relayout.py). The 26 edited files
in [`edits/base/`](../edits/base/) (step 3) are at their paths in this layout.

**`renames.tsv`** (8,067 rows; steps 4 and 5, the final names). Columns `release_name` (the qualified name in the
release, which identifies the declaration, namespace or field), `kind`, `name` (the last component of its name in
`projects/`), `qualified_name` (its qualified name there), `basis`, `confidence`, `differs_between_projects` and
`description`. These are the names chosen or confirmed deliberately; every name not in the table keeps the
dictionary's word. `basis` says where a name comes from. From step 4: `Read from the source`
(1,154 rows), `Published statements` (504), `First review` (216), `Same word and statement`
(138), `Changed after the second check` (65), `Second review` (62), `Follows the first framework version` (27),
`Decided after review` (18), `Parallel definition` (6). From step 5, the review of inherited words:
`Inherited word, renamed` (1,355: the dictionary's word had been written for another declaration, or is a
machine-made word naming a published result, and is not true of this one, which was named from its Lean code;
113 of these were kept on 17 December and renamed on the second reading of 18 December), `Inherited word, kept`
(927: the word was read against the declaration and is true of it; `name` is the dictionary's word),
`Machine-made name, renamed` (1,328) and `Machine-made name, kept` (902: the names read on 18 December, each a
machine-made name that mentions a published result or one of the 480 identified words; it is kept only where the
declaration is about what the name mentions), `Follows a renamed declaration` (590: 570 machine-made words built
on a word that was replaced, changed to match, and the 20 helper lemmas that the edits added beside a theorem
which was renamed, `…_gen` and `…_e1`, each spelled as its theorem with a suffix; these were not read individually
and have no confidence), and from the third reading `Third review, renamed` (733) and `Third review, kept` (42).
The third reading read 944 declarations, fields and namespaces (README, step 5; every decision is in
[`tools/inherited-words/third-pass.tsv`](../tools/inherited-words/third-pass.tsv)). A name that it replaced has the
basis `Third review, renamed` whatever the row had before: 603 of these rows are new, and 130 had another basis (51
`Machine-made name, kept`, 33 `Follows a renamed declaration`, 23 `Machine-made name, renamed`, 13 of the 16 rows
`Project 12: as in the other projects`, 4 `Inherited word, kept`, 3 `Inherited word, renamed`, 3 `Read from the
source`), so the counts above are those of the rows it left as they were. An item that it read and kept keeps the
row of its earlier reading; `Third review, kept` marks the 37 that no one had read before and five that had only
followed a rule (2 `Follows a renamed declaration` and the other 3 of project 12). Two of the 37 are theorems of a
file under `src/Statements/` (`rootIff_3`): the reading found the word false of them, and they keep it because no name
in those files is changed. Four declarations and one namespace in files that no proof file
imports were renamed too; they are in no index, so they have no row here, and
[`tools/inherited-words/unbuilt-renames.tsv`](../tools/inherited-words/unbuilt-renames.tsv) lists them.
`confidence` is the confidence (`high`, `medium` or `low`) stated by the reader whose name the row has; for a name
that is kept, that the word is true of the item. A name given by the second reading of 18 December carries that
reading's confidence, and a name of the third reading its first reader's. `reviewed` stands where the name was set in
review and no reader stated a confidence for it: in step 4 the names of the first review, in step 5 the names that a
second check, or the decision taken after it, put in place of the first reader's (273 in the passes of December,
before the third reading replaced some of them, and 42 in the third reading). The column is empty for names that follow a rule.
`differs_between_projects` is empty when the declaration reads the same in every project that has it; otherwise it
gives the groups of projects that share one version (for example `14 projects | zeros`). The descriptions are
editorial summaries, written and checked against the source by Claude readers; they are not the authors', and the
Lean text is the authority. No docstrings or comments were added to the Lean files. Some descriptions still spell a
name as it was before the final renaming. One namespace has one row for two words: the edition called it
`FourTermSeventhPowers` in project 12 and `ChildParentTheory` in project 04, and it is now `ValuationComplexes` in
both. A qualified name stands on two rows in two cases, where two declarations of the release now have one name
([`tools/inherited-words/same-name.tsv`](../tools/inherited-words/same-name.tsv)):
`ArithmeticProofFramework.SubmoduleSystem.ClosedImpl.pi` is one private theorem that has one release name in
projects 01 to 13 and another in projects 14 and 15, and no project has both; and
`Arithmetic.AbelianHeights.continuousOn_theta` is a private lemma of which projects 01, 03 and 15 hold copies with
the same statement in different files, under two release names. `release_name` identifies a row; `qualified_name`
does not in these two cases.

**`final-modules.tsv`** (35,420 rows; steps 4 and 5). Columns `release_module`, `path`, `projects`, `used_by_all_56_proofs`.
Each distinct `P`, `Q` and `R` module of the release, its path under `src/` in every project that contains it, the
number of such projects, and `yes` if all 56 proofs use it. A shared path does not mean the same text in every
project. Earlier steps: `modules.tsv` and `directory-layout.tsv`.

**`directories.tsv`** (951 rows; step 4). Columns `directory`, `confidence`, `description`. Directories of the final
layout below the roots `P/`, `Q/` and `R/`, with a description of what their files contain; 11 of the 962 such
directories, among them `P/Framework/`, have no row. Directories were formed from the import graph, so many of them
mix topics.

**`occurrences/`** (steps 4 and 5). One file per project, `<project>.jsonl.gz`: the replacements that turn each file of the
tree after step 3 into the file in `projects/`. Each line is a JSON array `[module, final_module, lines]` for one
file: `module` is its module name after step 3 (first layout), `final_module` its module name in `projects/`, and
`lines` an object whose keys are line numbers counted from 0 (as strings) and whose values are arrays
`[shift, col₁, len₁, text₁, col₂, len₂, text₂, …]`. Each triple replaces the `len` characters starting at
character `col` of the line (columns count Unicode code points in the line before any replacement; the spans are in
increasing order and do not overlap) by `text`. Then, if `shift` is positive, that many spaces are put at the start
of the line, and if it is negative, that many characters are removed from its start. A file that has no line in its
project's record keeps its module name and text. The function `apply` in
[`tools/check_final.py`](../tools/check_final.py) applies a record. For example, in `project-12.jsonl.gz`,

```json
["P.AbcPolynomialMethod.AffineHeights.AffineHeight2","P.AbcPolynomialMethod.WittGroupRepresentations.WittMonomialWeightsAndLifts",{"1":[0,14,59,"P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport"],"6":[0,10,54,"ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials"],"15":[0,4,16,"coordIndexWeight"],"60":[0,145,16,"coordIndexWeight",168,16,"coordIndexWeight"],"68":[0,4,54,"ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials"]}]
```

moves that file and replaces a module name in its second line, a namespace name in its 7th and 69th lines, and the
name of a definition in its 16th line and twice in its 61st.

**`unimported-files.tsv`** (154 rows). Columns `project`, `file`. The Lean files that no proof file imports. Lean
recorded no references for them in the builds from which the names were applied, so the final names were applied
to them from the text alone. See [`VERIFICATION.md`](../VERIFICATION.md#files-that-no-proof-file-imports) for how
they are built and checked. [`tools/check_unimported.py`](../tools/check_unimported.py) recomputes the list from the
`import` lines of `projects/` and compares it with this table (`--write` writes it).
