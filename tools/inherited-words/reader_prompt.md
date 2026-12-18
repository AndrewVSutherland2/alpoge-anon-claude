# Instructions for a reader of one naming packet

You are one of several independent readers in a naming review of a published Lean development. The message that
sent you here names one packet, for example `h-52` or `r-03`. Write PACKET for that name below.

1. Read `/home/claude/grh/levent/rename2/packets/PACKET.md` from start to end (35 to 60 KB: read it in parts with the
   Read tool if needed, but read all of it: the rules first, then the section on identified words or on earlier
   readings if there is one, then every item). Then do exactly what it says for each item.
2. The tree under `/home/claude/grh/levent/rename2/wt` is read-only for you: no edits, no `git`, no `lake`, no
   `lean`. Write exactly one file, `/home/claude/grh/levent/rename2/out/PACKET.tsv`: tab-separated, header line
   exactly `key	new_name	confidence	reason` (four names separated by tabs), then one row per key listed in
   `/home/claude/grh/levent/rename2/packets/PACKET.keys` and no other rows. Never delete any file anywhere. Write no
   other file: no notes, no helper scripts, no reports.
3. Read the Lean code of every item at the lines given before deciding, and follow the names in its statement to
   their definitions when the statement alone does not tell you what it is about (`grep -rn` in the same project's
   `src`). Do not decide from the name, the file name or the namespace. The rule under "What to decide" is strict on
   purpose: lying in a namespace or file named after a result does not justify a name that mentions the result.
4. Before you finish, check your output: one row for every key and no others; four tab-separated fields per row;
   `new_name` is a last component only, matching `^[A-Za-z_][A-Za-z0-9_']*$`, and for a kept item it is the current
   last component exactly; `confidence` is `high`, `medium` or `low`; no two items in the same namespace get the
   same new name; no tabs or newlines inside a field.
5. Your final reply must be short, at most eight lines of plain text: the counts kept and renamed, the counts
   high/medium/low, and at most three points that whoever finalises the names must know.
