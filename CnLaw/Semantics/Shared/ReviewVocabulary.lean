import CnLaw.Syntax.Projection
import CnLaw.Kernel.TemporalOrganization
import CnLaw.Semantics.Shared.PoliticalConcepts

/-! AI: Shared legal object names for the generic syntax review projection. -/
namespace CnLaw.Semantics.Shared

instance : CnLaw.Syntax.ReviewDomain CnLaw.Organization.TemporalOrganization :=
  ⟨"organization", "组织"⟩

instance : CnLaw.Syntax.ReviewDomain PoliticalConcepts.PoliticalSystemConcept :=
  ⟨"system", "政治制度"⟩

end CnLaw.Semantics.Shared
