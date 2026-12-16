import Lean
import CnLaw.Kernel.Edition

namespace CnLaw.Edition
open Lean

declare_syntax_cat editionIdentityRow
declare_syntax_cat editionHistoryAlias
syntax "legacy_year" : editionHistoryAlias
syntax "legacy_suffix " str : editionHistoryAlias
syntax "| " ident " => " str (editionHistoryAlias)? : editionIdentityRow
syntax "edition_keys " ident " for " str (" deprecated_aliases " str)? " where " editionIdentityRow+ : command

/-- AI: Author each identity once. The type is open; the compiled registry, not
the existence of a key value, determines whether an edition is recorded. -/
macro_rules
  | `(edition_keys $kind:ident for $instrument:str $[deprecated_aliases $since:str]? where $rows:editionIdentityRow*) => do
    let mut commands : Array (TSyntax `command) :=
      #[← `(abbrev $kind := CnLaw.Edition.Key $instrument)]
    let mut entries : Array (TSyntax `term) := #[]
    let mut suffixes : Array (TSyntax `term) := #[]
    let legacy := mkIdentFrom kind (kind.getId.str "legacyReviewSuffixes")
    let registered := mkIdentFrom kind (kind.getId.str "registeredKeys")
    for row in rows do
      match row with
      | `(editionIdentityRow| | $alias:ident => $date:str $[$aliasMode:editionHistoryAlias]?) =>
        let key := mkIdentFrom alias (kind.getId ++ alias.getId)
        let aliasDecl ← match since with
          | some dateOfDeprecation => `(@[deprecated "Use the registered edition key instead of the legacy constructor-style alias." (since := $dateOfDeprecation)]
              abbrev $key : $kind := ⟨$date⟩)
          | none => `(abbrev $key : $kind := ⟨$date⟩)
        commands := commands.push aliasDecl
        entries := entries.push (← `(($key, (CnLaw.Edition.Key.value $key))))
        if let some mode := aliasMode then
          let suffix ← match mode with
            | `(editionHistoryAlias| legacy_suffix $custom:str) => pure custom
            | `(editionHistoryAlias| legacy_year) => do
              let [year, _, _] := date.getString.splitOn "-" |
                Macro.throwErrorAt date "legacy_year requires an ISO date key"
              unless year.length == 4 && year.toList.all Char.isDigit do
                Macro.throwErrorAt date "legacy_year requires four year digits"
              pure (⟨Syntax.mkStrLit year⟩ : TSyntax `str)
            | _ => Macro.throwErrorAt mode "unknown legacy alias policy"
          suffixes := suffixes.push (← `(($key, $suffix)))
      | _ => Macro.throwErrorAt row "expected an edition alias and its stable key"
    commands := commands.push (← `(set_option linter.deprecated false in def $registered : List ($kind × String) := [$entries,*]))
    commands := commands.push (← `(set_option linter.deprecated false in def $legacy : List ($kind × String) := [$suffixes,*]))
    return mkNullNode commands

end CnLaw.Edition
