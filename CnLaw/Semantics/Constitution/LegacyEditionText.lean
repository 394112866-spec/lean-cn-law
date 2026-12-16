import CnLaw.Semantics.Constitution.Editions
import CnLaw.Generated.CorpusTextPins

namespace CnLaw.Semantics.Constitution

private def legacyEditionVersion (key : Edition) (locator : String)
    (windowExists :
      (constitutionFamily.windowFor? articleEditionDefaults.windows ⟨constitutionFamily.instrument, key.value⟩).isSome = true := by decide)
    (pinExists : (CnLaw.CorpusTextPins.lookup? locator).isSome = true := by decide) : CnLaw.Edition.Version :=
  let window :=
    (constitutionFamily.windowFor? articleEditionDefaults.windows ⟨constitutionFamily.instrument, key.value⟩).get windowExists
  ⟨constitutionFamily.instrument, locator, (CnLaw.CorpusTextPins.lookup? locator).get pinExists,
    window.begins, window.ending⟩

@[legal_auxiliary "AI: legacy access to the 2004 consolidated text",
  deprecated "Use the registered edition reference or an explicit text-position witness." (since := "2026-12-17")]
abbrev edition2004 : CnLaw.Edition.Version :=
  legacyEditionVersion ⟨"2004-03-14"⟩ "constitution-history/edition-2004.txt"

@[legal_auxiliary "AI: legacy access to the 2018 consolidated text",
  deprecated "Use the registered edition reference or an explicit text-position witness." (since := "2026-12-17")]
abbrev edition2018 : CnLaw.Edition.Version :=
  legacyEditionVersion ⟨"2018-03-11"⟩ "constitution-history/edition-2018.txt"

end CnLaw.Semantics.Constitution
