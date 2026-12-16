import CnLaw.Syntax.Article

/-! AI: One typed projection supplies the grammatical anchor, the edition-bound model and
the review binding. No token spelling is used to choose a semantic projection. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- AI: The semantic domain is registered with the type, not restated at each source node.
This is distinct from both the phrase's syntactic role and the shape of the projected model. -/
inductive ReviewForm where
  | set | qualifier | relation | propertyCategory
  deriving DecidableEq

def ReviewForm.labels : ReviewForm → String × String
  | .set => ("集合", "Set")
  | .qualifier => ("限定条件", "Qualifier")
  | .relation => ("关系", "Relation")
  | .propertyCategory => ("属性类别", "Property category")

class ReviewDomain (Object : Type) where
  key : String
  label : String
  labelEn : String
  form : Option ReviewForm := none

/-- AI: Bind the noun's actual object and derive its display domain. -/
def classifiedComponent [domain : ReviewDomain Object] (text explanation : String)
    (object : Object) (model : Object → Component)
    (facets : List ReviewScopeFacet := []) (ai : List CnLaw.Interpretation.ReviewAuthoredField := []) :
    SourceComponent Component :=
  ⟨text, domain.key, explanation, model object, facets, ai⟩

structure NodeProjection (Sentence : Type → Type) (Subject : Type) (Value : Type → Type) where
  anchor : Anchor
  sentence : BoundSentenceSyntax Sentence Subject
  project : ∀ Instant : Type, Value Instant

def NodeProjection.layout (node : NodeProjection Sentence Subject Value) : Layout :=
  .anchored node.anchor

def NodeProjection.review (node : NodeProjection Sentence Subject Value) : ReviewTypeBinding :=
  .reducedTermAtType node.project

def NodeProjection.modelAt? (node : NodeProjection Sentence Subject Value)
    (selected : ReadingTree) (Instant : Type) : Option (LegalModel (Value Instant)) :=
  let original := (node.sentence.model Instant).reading.source
  let target := selected.reading.source
  if original.provision.law == target.provision.law &&
      original.provision.article == target.provision.article &&
      original.provision.paragraph == target.provision.paragraph &&
      original.quotation == target.quotation then
    selected.project? node.anchor.slot node.anchor.role (node.project Instant)
  else none

/-- AI: A paired marker can reuse the same typed field without defining another model. -/
def NodeProjection.field {Sentence Value : Type → Type} {Subject : Type}
    (sentence : BoundSentenceSyntax Sentence Subject) (slot : Lean.Name) (role : PhraseKind)
    (select : ∀ {Instant : Type}, Sentence Instant → Value Instant) :
    NodeProjection Sentence Subject Value :=
  ⟨⟨slot, role⟩, sentence, fun Instant => select (sentence.syntax.model Instant)⟩

def NodeProjection.atSlot (node : NodeProjection Sentence Subject Value) (key : Lean.Name) :
    NodeProjection Sentence Subject Value :=
  {node with anchor := {node.anchor with slot := key}}

def NodeProjection.modification {Sentence Value : Type → Type} {Subject : Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (slot : Lean.Name) (field : ∀ {Instant : Type}, Sentence Instant → Value Instant) :
    NodeProjection Sentence Subject (fun Instant => CnLaw.Objects.PropertyAttribution Subject (Value Instant)) :=
  ⟨⟨slot, .modifier⟩, sentence, fun Instant => sentence.syntax.modifies field Instant⟩

def NodeProjection.coordination {Sentence Left Right : Type → Type} {Subject : Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (slot : Lean.Name) (left : ∀ {Instant : Type}, Sentence Instant → Left Instant)
    (right : ∀ {Instant : Type}, Sentence Instant → Right Instant) :
    NodeProjection Sentence Subject
      (fun Instant => CnLaw.Objects.PropertyCoordination Subject (Left Instant) (Right Instant)) :=
  ⟨⟨slot, .coordination⟩, sentence, fun Instant => sentence.syntax.coordinates left right Instant⟩

/-- AI: A punctuation anchor projects the entire typed coordination group. -/
def NodeProjection.coordinationGroup {Sentence First Second : Type → Type} {Subject : Type}
    {Rest : Type → List Type} (sentence : BoundSentenceSyntax Sentence Subject) (slot : Lean.Name)
    (first : ∀ {Instant : Type}, Sentence Instant → First Instant)
    (second : ∀ {Instant : Type}, Sentence Instant → Second Instant)
    (rest : ∀ {Instant : Type}, Sentence Instant → CnLaw.Objects.PropertyTail (Rest Instant)) :
    NodeProjection Sentence Subject
      (fun Instant => CnLaw.Objects.PropertyCoordinationGroup Subject (First Instant) (Second Instant) (Rest Instant)) :=
  ⟨⟨slot, .coordination⟩, sentence, fun Instant => sentence.syntax.coordinateGroup first second rest Instant⟩

/-- AI: Some values have a static type even though the provenance and applicable reading vary. -/
def NodeProjection.fixedReview (node : NodeProjection Sentence Subject (fun _ => Value)) :
    ReviewTypeBinding :=
  .reducedTerm (node.project CnLaw.TemporalValidity.Day)

/-- AI: Reuse the one authored typed node in the layout, review and model exports. -/
def NodeProjection.leaf (node : NodeProjection Sentence Subject Value) : Layout :=
  .projected ⟨node.anchor, node.review, fun selected Instant =>
    match node.modelAt? selected Instant with
    | some model => some ⟨Value Instant, model⟩
    | none => none⟩

def NodeProjection.fixedLeaf (node : NodeProjection Sentence Subject (fun _ => Value)) : Layout :=
  .projected ⟨node.anchor, node.fixedReview, fun selected Instant =>
    match node.modelAt? selected Instant with
    | some model => some ⟨Value, model⟩
    | none => none⟩

/-- AI: The projected term supplies the domain; the syntax anchor stays available
separately and is never chosen by the display label. -/
def NodeProjection.classifiedLeaf {Sentence Value : Type → Type} {Subject : Type}
    (node : NodeProjection Sentence Subject Value)
    [domain : ReviewDomain (Value CnLaw.TemporalValidity.Day)]
    (text explanation : String) (component : Component) (facets : List ReviewScopeFacet := [])
    (ai : List CnLaw.Interpretation.ReviewAuthoredField := []) : ClauseTree Component :=
  .projected node.leaf ⟨text, domain.key, explanation, component, facets, ai⟩

def NodeProjection.classifiedFixedLeaf {Sentence : Type → Type} {Subject Value : Type}
    (node : NodeProjection Sentence Subject (fun _ => Value))
    [domain : ReviewDomain Value]
    (text explanation : String) (component : Component) (facets : List ReviewScopeFacet := [])
    (ai : List CnLaw.Interpretation.ReviewAuthoredField := []) : ClauseTree Component :=
  .projected node.fixedLeaf ⟨text, domain.key, explanation, component, facets, ai⟩

end CnLaw.Syntax
