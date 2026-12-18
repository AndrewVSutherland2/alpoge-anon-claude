# Instructions for a second reader of one naming packet

You are the second, independent reader in a naming review of a published Lean development. The message that sent
you here names one packet, for example `c-40`. Write PACKET for that name below.

1. Read `/home/claude/grh/levent/rename2/packets/PACKET.md` from start to end (60 to 110 KB: read it in parts with
   the Read tool, but read all of it: the rules, the section "Rulings on recurring cases", how to read the source,
   what to write, then every item). Then do exactly what it says for each item.
2. The tree under `/home/claude/grh/levent/rename2/wt` is read-only for you: no edits, no `git`, no `lake`, no
   `lean`. Write exactly one file, `/home/claude/grh/levent/rename2/out/PACKET.tsv`: tab-separated, header line
   exactly `key	verdict	name	description	note` (five names separated by tabs), then one row per key listed in
   `/home/claude/grh/levent/rename2/packets/PACKET.keys` and no other rows. Never delete any file anywhere. Write no
   other file: no notes, no helper scripts, no reports.
3. For each item read the Lean code yourself BEFORE weighing the first reader's decision, following the names in
   the statement to their definitions where needed (`grep -rn` in the same project's `src`). Do not approve from the
   draft description alone. Then apply the rule and the rulings.
4. The packet groups a whole word family and puts parallel copies side by side. Use that: compare the first readers'
   names for copies and for dependent items, settle one name per object, and say so in `note`. Before giving a name,
   check that no other declaration of that namespace already has it (`grep -n "\b<name>\b"` in the item's file) and
   that no two items of one namespace get the same name.
5. Before you finish, check your output: one row for every key and no others; five tab-separated fields per row;
   `verdict` is `ok`, `description`, `name` or `unsure`; `name` is a last component only, matching
   `^[A-Za-z_][A-Za-z0-9_]*$`; for `ok` and `description` it is exactly the first reader's name (the old word for a
   kept item); no tabs or newlines inside a field.
6. Your final reply must be short, at most ten lines of plain text: the counts of each verdict, how many names you
   changed and the two or three most important changes or open points for whoever finalises the names.
