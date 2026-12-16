import Lean
import CnLaw.Kernel.LegalModel.Attributes

namespace CnLaw.Edition
open Lean

declare_syntax_cat editionIdentityRow
declare_syntax_cat editionHistoryAlias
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
            | _ => Macro.throwErrorAt mode "unknown legacy alias policy"
          suffixes := suffixes.push (← `(($key, $suffix)))
      | _ => Macro.throwErrorAt row "expected an edition alias and its stable key"
    commands := commands.push (← `(set_option linter.deprecated false in def $registered : List ($kind × String) := [$entries,*]))
    commands := commands.push (← `(set_option linter.deprecated false in def $legacy : List ($kind × String) := [$suffixes,*]))
    return mkNullNode commands

declare_syntax_cat editionCatalogRow
declare_syntax_cat editionCatalogIdentity
syntax str : editionCatalogIdentity
syntax ident str : editionCatalogIdentity
syntax "| " ident " => " str (num)? : editionCatalogRow
syntax (name := editionsCmd) "editions " ident " : " ident " for " editionCatalogIdentity
  &" titled " str " where " editionCatalogRow+ : command

/-- AI: The catalog declares version identities and optional commencement dates.
Original-text locators and compatibility aliases are independent. -/
macro_rules
  | `(editions $family:ident : $kind:ident for $identity:editionCatalogIdentity titled $title:str where $rows:editionCatalogRow*) => do
    let (instrument, pending) ← match identity with
      | `(editionCatalogIdentity| $id:str) => pure (id, false)
      | `(editionCatalogIdentity| $mode:ident $id:str) =>
        if mode.getId == `pending then pure (id, true)
        else Macro.throwErrorAt mode "expected pending"
      | other => Macro.throwErrorAt other "expected a registered law identifier or pending key"
    if instrument.getString.trimAscii.isEmpty then
      Macro.throwErrorAt identity "a catalog needs a nonempty law key"
    let mut keyRows : Array (TSyntax `editionIdentityRow) := #[]
    let mut catalogRows : Array (TSyntax `term) := #[]
    let catalog := mkIdentFrom kind (kind.getId.str "catalog")
    let registered := mkIdentFrom kind (kind.getId.str "registeredKeys")
    let defaults := mkIdentFrom family (Name.mkSimple "articleEditionDefaults")
    for row in rows do
      match row with
      | `(editionCatalogRow| | $id:ident => $date:str $[$day:num]?) =>
        keyRows := keyRows.push (← `(editionIdentityRow| | $id => $date))
        let key := mkIdentFrom id (kind.getId ++ id.getId)
        let start ← match day with
          | none => `(none)
          | some day => `(some $day)
        catalogRows := catalogRows.push (← `(⟨$key, $start⟩))
      | other => Macro.throwErrorAt other "expected a version catalog row"
    let commands : Array (TSyntax `command) := #[
      ← `(edition_keys $kind for $instrument where $keyRows*),
      ← `(@[legal_auxiliary "AI: edition identities and declared commencement dates"]
        def $catalog : List (CnLaw.Edition.CatalogRow $instrument) := [$catalogRows,*])]
    let windows ← `((CnLaw.Edition.CatalogRow.compileSuccessive $catalog).get (by decide))
    let commands ← if pending then
      pure (commands.push (← `(@[legal_auxiliary "AI: version catalog with pending law identity"]
        def $family : CnLaw.LawSource.PendingEditionCatalog $instrument :=
          { title := $title, rows := $catalog, uniqueVersions := by decide, windows := $windows })))
    else
      pure (commands ++ #[
        ← `(@[legal_edition_family]
          def $family : CnLaw.Edition.Family $kind :=
            { instrument := $instrument
              registered := CnLaw.Edition.Family.namedRows $instrument $title $registered
              nonempty := by decide
              sameInstrument := by decide
              uniqueKeys := by decide
              uniqueValues := by decide }),
        ← `(@[legal_auxiliary "AI: article edition inputs derived from the instrument's catalog"]
          def $defaults : CnLaw.Edition.ArticleDefaults $kind := ⟨$family, $windows, []⟩)])
    return mkNullNode commands

end CnLaw.Edition
