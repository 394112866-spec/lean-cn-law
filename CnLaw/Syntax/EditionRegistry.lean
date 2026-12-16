import Lean
import CnLaw.Kernel.Edition

namespace CnLaw.Edition
open Lean

declare_syntax_cat editionIdentityRow
syntax "| " ident " => " str : editionIdentityRow
syntax "edition_keys " ident " for " str " where " editionIdentityRow+ : command

/-- AI: Author each identity once. The type is open; the compiled registry, not
the existence of a key value, determines whether an edition is recorded. -/
macro_rules
  | `(edition_keys $kind:ident for $instrument:str where $rows:editionIdentityRow*) => do
    let mut commands : Array (TSyntax `command) :=
      #[← `(abbrev $kind := CnLaw.Edition.Key $instrument)]
    let mut entries : Array (TSyntax `term) := #[]
    let registered := mkIdentFrom kind (kind.getId.str "registeredKeys")
    for row in rows do
      match row with
      | `(editionIdentityRow| | $alias:ident => $date:str) =>
        let key := mkIdentFrom alias (kind.getId ++ alias.getId)
        commands := commands.push (← `(abbrev $key : $kind := ⟨$date⟩))
        entries := entries.push (← `(($key, (CnLaw.Edition.Key.value $key))))
      | _ => Macro.throwErrorAt row "expected an edition alias and its stable key"
    commands := commands.push (← `(def $registered : List ($kind × String) := [$entries,*]))
    return mkNullNode commands

end CnLaw.Edition
