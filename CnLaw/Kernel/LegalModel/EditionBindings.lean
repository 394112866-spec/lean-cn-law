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

/-- Reuse a candidate at an independently verified retained source. Do not
    carry it across laws, positions or changes in wording. Interpretive context
    beyond the quoted provision must still be checked by the caller. -/
def candidateAtRetainedSource? (inForce : SourceText → C → Prop) (source : SourceText)
    (model : LegalModel (CnLaw.Interpretation.Candidate C)) :
    Option (LegalModel (CnLaw.Interpretation.Candidate C)) := do
  let original := model.reading.source
  let target := source.provision
  let .registered law := target.law | none
  if original.provision.law != target.law ||
      original.provision.article != target.article ||
      original.provision.paragraph != target.paragraph ||
      original.quotation != source.quotation then none
  else
    let candidate := model.expected
    some ⟨{ model.reading with source := source },
      { candidate with
        id := if source = original then candidate.id else candidate.id ++ "@" ++ target.edition
        provisionId := s!"{law}:{target.edition}:{target.article.key}:{target.paragraph}"
        methods := model.reading.methods
        applies := fun c => inForce source c ∧ candidate.applies c
        holds := fun c => inForce source c ∧ candidate.holds c }⟩

end CnLaw.LegalModel
