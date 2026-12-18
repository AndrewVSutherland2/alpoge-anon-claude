# The review of inherited words

The scripts of step 5 of “How this edition was made” in the [README](../../README.md#how-this-edition-was-made)
(17 December 2026), copied unchanged from the working directory in which they ran. Like the scripts in
[`../final/`](../final/README.md), on which they build, they are included for the record and do not run from this
repository: they read working data that is not in it (the `.ilean` files of a build of the tree before the final
renaming, a frozen copy of that tree, the readers' answers and intermediate tables) at absolute paths of that
working directory, and import modules of step 4's working directory. What they produced is in
[`names/`](../../names/README.md) and `projects/`; [`tools/check_final.py`](../check_final.py) checks that result
from the release and the tables in `names/` alone.

| File | |
| --- | --- |
| `inventory.py` | lists every declaration, namespace and structure field that carries a dictionary word written for one identified declaration, or a machine-made word built from a published name |
| `brief2.md`, `packets2.py` | the instructions for the first readers, and the packets of items given to each (source lines, where else the word occurs) |
| `checkpackets.py` | the packets for the second, independent check of every decision, name and description (its instructions are in the script) |
| `relmap.py`, `scoped12.py` | from names in the release to names in the tree before the final renaming; the 17 words of project 12 ([`names/scoped.tsv`](../../names/scoped.tsv)): the shared declarations that take the name they have in the other projects (`scoped-follow.tsv`), and the packet for the rest |
| `merge2.py` | merges the readers' decisions, the second check and the reconciliations (`reconcile2.tsv`) and corrected descriptions (`desc-fixes.tsv`) into one map and checks it (collisions, the same statement named twice, identifiers) |
| `derived.py`, `derive.py` | machine-made words built on a replaced word: which declarations depend on a renamed carrier of that word, and the names that follow (`derived-names.tsv`); two of the 608 were set by hand where the rule finds the wrong referent, and `derive.py` reads them from `derived-overrides.tsv`, so that a new run writes the same table |
| `layout3.py` | the files named after a renamed declaration |
| `remap.sh` | the steps above in order (merge, derived names, merge again, `layout3.py`), then `layout4.py` (below) |
| `rename.py`, `run_project.py` | step 4's per-file renamer, extended: local names, section labels and one local notation; where Lean ends an identifier; continuation lines; and, in files that no proof file imports, qualified references into other such files |
| `regen.sh`, `patch_unbuilt2.py`, `shape.py`, `seal_tree.py`, `apply_tree.sh` | in this order: regenerate all projects from the tree before the final renaming (the script removes an earlier run under the same tag only in a real directory directly under `trees/`, writes its logs, the records and its marker each to a file of its own that is then moved into place, stops at the first project that fails and marks the tree complete only when all 15 are done; the record archives carry no time stamp, so two runs give the same bytes); the one remaining correction in a file that no proof file imports (`unbuilt-fixes.tsv`); the check against the published tree that in every changed line nothing but names differs (the text around the names, every space and digit of it and every comment, string and character literal, is the same byte for byte, and no changed name is a keyword of Lean, as Lean lists its tokens and the words that begin its tactics with Mathlib imported: `lean-keywords.tsv`, written by `TokenDump.lean` in a built project; a keyword with punctuation and letters, such as `#check`, is one fixed piece of text; the four lines that declare the renamed local notation, and the six places where a field the review renamed `congr` is written, are counted apart); the seal (the Lean files of each project are exactly the modules of the tree before the final renaming at the places the map gives them, and a manifest with the hash of every file); the copy into the repository, which removes files the tree does not have and is therefore refused unless the tree still matches its manifest and every destination is the project it is meant for, by the table the tree was sealed with and by the destination's own lakefile |
| `gen_names2.py` | writes `names/renames.tsv` and `names/final-modules.tsv` and copies the records of replacements to `names/occurrences/`; after it, `tools/check_unimported.py --write` rewrites `names/unimported-files.tsv` for the new file names |
| `cascade_scan.py` | where files outside `projects/` mention a name or path that changed |
| `orig_names_final2.py`, `edited_final2.py` | for the explorer: the release name of every constant of a build of the new tree (with the check that each corresponds to exactly one constant of the build of the edited release), and the final paths of the edited files |

## The passes of 18 December

The review was extended on 18 December 2026 (README, step 5): machine-made names that mention a published result or
one of the 480 identified words, a second reading of the machine-made names kept on 17 December, the file names, and
the declarations in files that no proof file imports. `merge2.py`, `gen_names2.py` and `cascade_scan.py` above are
the versions after these passes; `reconcile2.tsv` and `derived-names.tsv` likewise.

| File | |
| --- | --- |
| `inventory3.py` | lists the names of the new pass: a dictionary word that is not one of the 480, still carried, and that has a token naming a published result or contains one of the 480 words; structure fields of the same kind; and the machine-made names kept on 17 December, for a second reading |
| `brief3.md`, `packets3.py`, `packets3r.py`, `reader_prompt.md` | the readers' instructions with the stricter rule, the packets (items file by file; for the second reading, with the description and reason of 17 December), and the instruction given to each reader |
| `reread.py`, `reread-changes.tsv` | the names of the second reading that are now renamed |
| `checkpackets3.py`, `checker_prompt.md` | the packets for the second, independent check, grouped by word family so that parallel copies sit side by side, with the rulings on recurring cases (in the script) |
| `filebrief.md`, `filepackets.py`, `filecheckbrief.md`, `filecheck.py`, `filemerge.py` | the file-name review: which files are items, the two readers' instructions and packets, and the merge into `file-names.tsv` (`file-reconcile.tsv`: three names settled after the two readings) |
| `layout4.py` | applies the file names of `file-names.tsv` on top of `layout3.py`'s result |
| `fileinventory3.py`, `filebrief3.md`, `filecheck3.py`, `filecheckbrief3.md`, `filemerge3.py` | the second file-name pass. The first one had listed the files that `layout3.py` left, and `layout3.py` counts a file word as affected only if it is a word of the inventory of 17 December; the files named with the words read afterwards were not on that list. `fileinventory3.py` takes the inventory from the finished tree instead: a file is an item when its name mentions a published result or one of the 480 words, it was not read in the first pass, and no declaration or namespace of the file has that name under a name that was itself read or chosen (79 files). The other scripts are those of the first pass for these items, with the stricter rule in the two instructions; `filemerge3.py` appends the decisions to `file-names.tsv` (rows `G-001` to `G-079`; 244 rows in all) |
| `packet-unimported-1.md`, `unimported-1.tsv`, `unimported-1-check.tsv`, `packet-unimported-2.md`, `unimported-2.tsv` | the twelve declarations in files that no proof file imports: packets, the reader's decisions and the second check of the first six (the six of the second packet were all kept; each statement contains Mathlib's `dedekindZeta` or `riemannZeta`) |
| `unbuilt-files.tsv`, `unbuilt-renames.tsv`, `patch_unbuilt_decl.py` | the file names of the first six, the four declarations renamed in those files with every line that mentions them, and the script that applies these replacements to the text |
| `local3-assign.tsv` | the neutral words given on 18 December to 32 words of the new pass that are also local names (the words of renamed structure fields included), in the order they were assigned; `merge2.py` reads it so that the numbers stay as assigned |
| `rename.py` (above) | also corrected on 18 December: in `rcases h with a \| w` the last alternative is a local name, not the tag of a case arm, and is no longer renamed like the structure field or constructor of that word (found by a trial build of project 14) |
| `same-name.tsv` | the two qualified names that two declarations of the release now share, with the reason (one theorem under two release names in different projects; private copies of one lemma in different files); `merge2.py` checks the first kind against the constants of each project and reports any other shared name as a collision, `gen_names2.py` checks that `names/renames.tsv` has no other and that the copies of the second kind are all private |
| `delta_check.py` | checks that a tree with new file names is the previous tree with files moved and import lines changed, and nothing else: every line has one expected line in the new tree, so an import of a moved module left as it was is reported too, and so is a tree that is missing; the imports are found by the header reader of `tools/check_unimported.py`, which gives where each module name stands, so an import with a comment in it or a quoted name is found like any other |
