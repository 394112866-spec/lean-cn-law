import CnLaw.Kernel.Objects
import CnLaw.Kernel.LegalModel

namespace CnLaw.Objects
open CnLaw.LegalModel

/-- 群体身份不变；各时点的成员属性是人的谓词，不是组织或成员名单。 -/
abbrev TemporalPersonCollection (Instant CollectionId : Type) :=
  TemporalObject Instant CollectionId Unit (PersonId → Prop) CnLaw.LawSource.SourceText

/-- AI: Read the collection's identity and readings without querying membership. -/
def TemporalPersonCollection.concept
    (collection : TemporalPersonCollection Instant CollectionId) : TemporalConcept CollectionId :=
  ⟨collection.id, collection.readings⟩

/-- AI: Describe the constituencies associated with a collection without asserting
that their union, or any other candidate set, equals its actual members. -/
structure TemporalPersonCollection.Constituencies (Instant CollectionId Criterion : Type) where
  collection : TemporalPersonCollection Instant CollectionId
  criteria : List Criterion

/-- 只有唯一适用的记录给出成员范围。缺项或多项未决都不是空集合。 -/
def TemporalPersonCollection.membersAt [DecidableEq CollectionId]
    (collection : TemporalPersonCollection Instant CollectionId)
    (readingApplies : ConceptReading → Instant → Bool) :
    TemporalMemberSet Instant PersonId := fun instant =>
  match collection.attributesAt readingApplies () instant with
  | [record] => some record.value
  | _ => none

end CnLaw.Objects
