import CnLaw.Syntax.Projection
import CnLaw.Kernel.TemporalOrganization
import CnLaw.Kernel.TemporalPersonCollection
import CnLaw.Semantics.Shared.PoliticalConcepts
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Shared.LegalIdentityRelations
import CnLaw.Semantics.Shared.Qualifiers

/-! AI: Shared legal object names for the generic syntax review projection. -/
namespace CnLaw.Semantics.Shared

instance : CnLaw.Syntax.ReviewDomain CnLaw.Organization.TemporalOrganization :=
  ⟨"organization", "组织", "Organization", none⟩

instance : CnLaw.Syntax.ReviewDomain PoliticalConcepts.PoliticalSystemConcept :=
  ⟨"system", "政治制度", "Political system", none⟩

instance : CnLaw.Syntax.ReviewDomain ActionVocabulary.TemporalAction :=
  ⟨"action", "动作", "Action", none⟩

instance : CnLaw.Syntax.ReviewDomain LegalIdentityRelations.TemporalPersonStatus :=
  ⟨"qualifier", "个人身份", "Personal status", some .qualifier⟩

instance : CnLaw.Syntax.ReviewDomain Qualifiers.TemporalQualifier :=
  ⟨"qualifier", "限定词", "Qualifier", none⟩

instance {Subject Value : Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyAttribution Subject Value) :=
  ⟨"modification", "属性归属", "Property attribution", some .relation⟩

instance {Subject Left Right : Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyCoordination Subject Left Right) :=
  ⟨"coordination", "属性并列", "Property coordination", some .relation⟩

instance : CnLaw.Syntax.ReviewDomain CnLaw.Organization.OrganizationCategory :=
  ⟨"organizationType", "组织类别", "Organization category", some .propertyCategory⟩

instance : CnLaw.Syntax.ReviewDomain PoliticalConcepts.PoliticalSystemSet :=
  ⟨"system", "制度", "Political system", some .set⟩

instance : CnLaw.Syntax.ReviewDomain PoliticalConcepts.Ideology :=
  ⟨"ideology", "主义", "Ideology", none⟩

instance {Instant CollectionId : Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.TemporalPersonCollection Instant CollectionId) :=
  ⟨"collective", "人", "Person", some .set⟩

instance {Subject First Second : Type} {Rest : List Type} :
    CnLaw.Syntax.ReviewDomain (CnLaw.Objects.PropertyCoordinationGroup Subject First Second Rest) :=
  ⟨"coordination", "属性并列", "Property coordination", some .relation⟩

end CnLaw.Semantics.Shared
