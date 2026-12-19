import Mathlib
/-! Prints the words that Lean's parser treats as keywords, with Mathlib imported: every token of the token table
(`token<TAB>word`), and for each syntax category the words that begin one of its parsers (`<category><TAB>word`).
The second list is needed because the names of tactics are not in the token table: the tactic category reads its
leading identifiers itself. Run inside a built project: `lake env lean TokenDump.lean > lean-keywords.tsv`. -/
open Lean Parser in
#eval show CoreM Unit from do
  let env ← getEnv
  for t in (getTokenTable env).findPrefix "" do IO.println s!"token\t{t}"
  for (cat, c) in (parserExtension.getState env).categories.toList do
    for (k, _) in c.tables.leadingTable do IO.println s!"{cat}\t{k}"
