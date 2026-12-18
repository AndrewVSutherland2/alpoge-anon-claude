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
| `merge2.py` | merges the readers' decisions, the second check and the reconciliations (`reconcile2.tsv`) into one map and checks it (collisions, the same statement named twice, identifiers) |
| `derived.py`, `derive.py` | machine-made words built on a replaced word: which declarations depend on a renamed carrier of that word, and the names that follow (`derived-names.tsv`) |
| `layout3.py` | the files named after a renamed declaration |
| `remap.sh` | the four steps above in order |
| `rename.py`, `run_project.py` | step 4's per-file renamer, extended: local names, section labels and one local notation; where Lean ends an identifier; continuation lines; and, in files that no proof file imports, qualified references into other such files |
| `regen.sh`, `patch_unbuilt2.py`, `shape.py`, `apply_tree.sh` | regenerate all projects from the tree before the final renaming; the one remaining correction in a file that no proof file imports (`unbuilt-fixes.tsv`); the check that every changed line differs only in identifier words; copy into the repository |
| `gen_names2.py` | writes `names/renames.tsv` and `names/final-modules.tsv` and copies the records of replacements to `names/occurrences/` |
| `cascade_scan.py` | where files outside `projects/` mention a name or path that changed |
| `orig_names_final2.py`, `edited_final2.py` | for the explorer: the release name of every constant of a build of the new tree (with the check that each corresponds to exactly one constant of the build of the edited release), and the final paths of the edited files |
