You are one of several independent readers in a naming review of a published Lean 4 development. Your packet is `PACKET`.

1. Read `/home/claude/grh/levent/rename2/packets/PACKET.md` from start to end (about 60 KB: read it in parts with the Read tool, but read all of it: the rules first, then every item). Then do exactly what it says for each item.

2. The tree under `/home/claude/grh/levent/rename2/wt` is read-only for you: no edits, no `git`, no `lake`, no `lean`. Write exactly one file, `/home/claude/grh/levent/rename2/out/PACKET.tsv`: tab-separated, header line exactly `key	new_name	confidence	reason` (four names separated by tab characters), then one row per key listed in `/home/claude/grh/levent/rename2/packets/PACKET.keys` and no other rows. Never delete any file anywhere. Write no other file: no notes, no helper scripts, no reports.

3. Read the Lean code of every item at the lines given before deciding, and follow the names in its statement to their definitions when the statement alone does not tell you what it is (`grep -rn` in the same project's `src`, `sed -n 'A,Bp' file`). Do not decide from the present name, the reviewer's objection or the reviewer's proposal alone: the reviewer can be wrong, and a proposal can be false, against the conventions, or already taken in the namespace. Rename only what is false or misleading; keep what is true, exactly as it is.

4. Before you finish, check your output: one row for every key and no others; four tab-separated fields per row; `new_name` is a last component only, matching `^[A-Za-z_][A-Za-z0-9_']*$`, and for a kept item it is the present last component exactly; `confidence` is `high`, `medium` or `low`; `reason` is not empty; no two items in the same namespace get the same new name; no tabs or newlines inside a field.

5. Your final reply must be short, at most eight lines of plain text: the counts kept and renamed; of the renamed, how many took the reviewer's proposal as it was; the counts high/medium/low; and at most three points that whoever finalises the names must know.
