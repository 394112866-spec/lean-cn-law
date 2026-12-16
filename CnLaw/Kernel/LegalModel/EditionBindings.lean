import CnLaw.Kernel.LegalModel

/-! Source locations and validity derived from an explicitly retained provision. -/
namespace CnLaw.LegalModel
open LawSource TemporalValidity

/-- One source declaration for an article or subdivision whose text is verified as retained.
The retained edition list is evidence, not a rule that copies text into other editions. -/
structure RetainedProvision {Edition : Type} [DecidableEq Edition] (family : CnLaw.Edition.Family Edition) where
  article : ArticleId
  paragraph : String := ""
  path : StructuralPath := []
  editions : List Edition
  evidence : List (CnLaw.Edition.WindowEvidence Edition)
  complete : (family.retainedWindow? evidence editions).isSome = true := by decide

def RetainedProvision.window {Edition : Type} [DecidableEq Edition]
    {family : CnLaw.Edition.Family Edition} (binding : RetainedProvision family) : ProvisionWindow :=
  family.retainedWindow binding.evidence binding.editions binding.complete

/-- For export: derive exact version addresses and the same evidenced continuity window.
This does not say that every sentence of the article has identical wording or effect. -/
def RetainedProvision.continuity {Edition : Type} [DecidableEq Edition]
    {family : CnLaw.Edition.Family Edition} (binding : RetainedProvision family) :
    List (Provision × ProvisionWindow) :=
  let window := binding.window
  let corpus := match window.scope with
    | .corpus id | .provision id _ _ => id
  binding.editions.filterMap fun edition =>
    (family.reference? edition).map fun ref =>
      ((SourceText.inEdition ref binding.article binding.paragraph "").provision,
        { window with scope := .provision corpus binding.article binding.path })

end CnLaw.LegalModel
