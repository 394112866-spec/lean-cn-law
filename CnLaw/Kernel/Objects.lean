/-!
# 法律对象、人员与性质

只提供通用类型；具体身份、成员资格、对象分类和法律性质须由调用模块解释并绑定法源。
-/

namespace CnLaw.OfficeHolding

/-- 人员的稳定身份标识。不是组织标识，也不预设自然人身份材料。保留既有公开名称。 -/
structure PersonId where
  key : String
  deriving DecidableEq, Repr

end CnLaw.OfficeHolding

namespace CnLaw.Objects

universe u v w

/-- 与既有任职接口共用同一个人员身份类型。 -/
abbrev PersonId := CnLaw.OfficeHolding.PersonId

/-- 指定某个对象的分类和性质。分类不同于身份，性质的含义由调用方决定。 -/
structure ObjectProfile (Identity : Type u) (Classification : Type v) (Property : Type w) where
  subject : Identity
  classification : Classification
  properties : List Property

/-- 将一个有类型的性质指向它所修饰的对象，不自动推出事实或法律效果。 -/
structure PropertyAttribution (Identity : Type u) (Property : Type v) where
  subject : Identity
  property : Property
  deriving DecidableEq

/-- 同一对象的两项并列性质，保留原文顺序，不强加逻辑运算或优先顺位。 -/
structure PropertyCoordination (Identity : Type u) (Property : Type v)
    (Next : Type v := Property) where
  subject : Identity
  previous : Property
  next : Next
  deriving DecidableEq

/-- AI: A typed sentence and its subject, independent of any review display. -/
structure SentenceSyntax (Sentence : Type → Type) (Subject : Type) where
  model : ∀ Instant : Type, Sentence Instant
  subject : ∀ {Instant : Type}, Sentence Instant → Subject

/-- AI: Relate a sentence property to the subject it modifies. -/
def SentenceSyntax.modifies {Field : Type → Type} (sentence : SentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) (instant : Type) :
    PropertyAttribution Subject (Field instant) :=
  ⟨sentence.subject (sentence.model instant), select (sentence.model instant)⟩

/-- AI: Relate two properties in their source order, without adding logical conjunction. -/
def SentenceSyntax.coordinates {Left Right : Type → Type} (sentence : SentenceSyntax Sentence Subject)
    (left : ∀ {Instant : Type}, Sentence Instant → Left Instant)
    (right : ∀ {Instant : Type}, Sentence Instant → Right Instant) (instant : Type) :
    PropertyCoordination Subject (Left instant) (Right instant) :=
  ⟨sentence.subject (sentence.model instant), left (sentence.model instant), right (sentence.model instant)⟩

end CnLaw.Objects
