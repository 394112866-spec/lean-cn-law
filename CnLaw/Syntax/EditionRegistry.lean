import CnLaw.Generated.CorpusTextPins
import Lean
import CnLaw.Kernel.LegalModel.Attributes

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

declare_syntax_cat editionCatalogRow
declare_syntax_cat editionCommencementSpec
syntax "commences " num &" announced_at " str : editionCommencementSpec
syntax "commences " num &" pin_for_use " ident : editionCommencementSpec
syntax "| " ident " => " str &" text " str
  (editionHistoryAlias)? (editionCommencementSpec)? : editionCatalogRow
syntax (name := editionCatalogCmd) "edition_catalog " ident " for " str &" titled " str
  &" successive " ident &" legacy_windows " ident &" since " str " where " editionCatalogRow+ : command

/-- AI: One authored row supplies the identity, fixed text locator and any
independent commencement witness. Bookkeeping declarations are generated. -/
macro_rules
  | `(edition_catalog $kind:ident for $instrument:str titled $title:str successive $family:ident
      legacy_windows $oldWindows:ident since $aliasDate:str where $rows:editionCatalogRow*) => do
    let mut keyRows : Array (TSyntax `editionIdentityRow) := #[]
    let mut catalogRows : Array (TSyntax `term) := #[]
    let mut aliases : Array (TSyntax `command) := #[]
    let compiled := mkIdentFrom kind (kind.getId.str "catalogEvidence")
    let catalog := mkIdentFrom kind (kind.getId.str "catalog")
    let registered := mkIdentFrom kind (kind.getId.str "registeredKeys")
    let suffixes := mkIdentFrom kind (kind.getId.str "legacyReviewSuffixes")
    let defaults := mkIdentFrom family (Name.mkSimple "articleEditionDefaults")
    for row in rows do
      match row with
      | `(editionCatalogRow| | $id:ident => $date:str text $locator:str
          $[$history:editionHistoryAlias]? $[$commencement:editionCommencementSpec]?) =>
        keyRows := keyRows.push (← `(editionIdentityRow| | $id => $date $[$history]?))
        let key := mkIdentFrom id (kind.getId ++ id.getId)
        let start ← match commencement with
          | none => `(none)
          | some spec =>
            match spec with
            | `(editionCommencementSpec| commences $day:num announced_at $source:str) =>
                `(some (CnLaw.Edition.CatalogCommencement.announced $day $source))
            | `(editionCommencementSpec| commences $day:num pin_for_use $old:ident) =>
                let quoteName := mkIdentFrom id ((kind.getId ++ id.getId).str "pinnedVersion")
                aliases := aliases.push (← `(set_option linter.deprecated false in
                  @[legal_auxiliary "AI: access to a pinned original from the catalog"]
                  def $quoteName : CnLaw.Edition.Version := (($family).pinnedText $key).get (by decide)))
                aliases := aliases.push (← `(@[legal_auxiliary "AI: compatibility alias for a catalog version",
                    deprecated $quoteName (since := $aliasDate)] abbrev $old : CnLaw.Edition.Version := $quoteName))
                `(some (CnLaw.Edition.CatalogCommencement.pinned $day))
            | other => Macro.throwErrorAt other "expected commencement evidence"
        catalogRows := catalogRows.push (← `(⟨$key, ⟨$locator,
          (CnLaw.CorpusTextPins.lookup? $locator).get (by decide)⟩, $start⟩))
      | other => Macro.throwErrorAt other "expected a version catalog row"
    let commands : Array (TSyntax `command) := #[
      ← `(edition_keys $kind for $instrument deprecated_aliases $aliasDate where $keyRows*),
      ← `(set_option linter.deprecated false in
        @[legal_auxiliary "AI: single source table for edition identities, text locators and commencement evidence"]
        def $catalog : List (CnLaw.Edition.CatalogRow $instrument) := [$catalogRows,*]),
      ← `(@[legal_auxiliary "AI: compile the expressly continuous supersession chain without repeating ends"]
        private def $compiled : CnLaw.Edition.CatalogEvidence $instrument :=
          (CnLaw.Edition.CatalogRow.compileSuccessive $catalog).get (by decide)),
      ← `(@[legal_edition_family]
        def $family : CnLaw.Edition.Family $kind :=
          { instrument := $instrument
            registered := CnLaw.Edition.Family.namedRows $instrument $title $registered
            nonempty := by decide
            sameInstrument := by decide
            uniqueKeys := by decide
            uniqueValues := by decide
            pinnedVersions := ($compiled).pinned }),
      ← `(@[legal_auxiliary "AI: article edition inputs derived from the instrument's catalog"]
        def $defaults : CnLaw.Edition.ArticleDefaults $kind := ⟨$family, ($compiled).windows, $suffixes⟩),
      ← `(@[legal_auxiliary "AI: compatibility alias for windows derived from the catalog",
          deprecated "Use articleEditionDefaults.windows." (since := $aliasDate)]
        abbrev $oldWindows := (CnLaw.Edition.ArticleDefaults.windows $defaults))]
    return mkNullNode (commands ++ aliases)

end CnLaw.Edition
