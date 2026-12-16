import CnLaw.Kernel.Objects
import CnLaw.Kernel.LegalModel

/-! AI: Project typed record fields for an existing Norm comparison without creating a second legal model. -/
namespace CnLaw.LegalModel

/-- AI: Each field retains its own equality type; the comparison identifies only the field. -/
structure ProjectionField (α : Type) where
  name : Lean.Name
  agrees : α → α → Bool
  reflexive : ∀ value, agrees value value = true

def ProjectionField.on [DecidableEq β] (name : Lean.Name) (get : α → β) : ProjectionField α :=
  ⟨name, fun expected actual => decide (get expected = get actual), fun _ => by simp⟩

/-- AI: Unique field names let the existing comparator check an omission of each field individually. -/
structure StructuredFields (α : Type) where
  fields : List (ProjectionField α)
  unique : (fields.map ProjectionField.name).Nodup := by decide

def StructuredFields.normShape (shape : StructuredFields α) (model : LegalModel α) :
    LegalModel (List Lean.Name) :=
  ⟨model.reading, shape.fields.map ProjectionField.name⟩

def StructuredFields.matching (shape : StructuredFields α) (expected actual : α) : List Lean.Name :=
  (shape.fields.filter fun field => field.agrees expected actual).map ProjectionField.name

/-- AI: A field's value, not a textual label invented by the decoder, determines whether it matches. -/
def StructuredFields.decode (shape : StructuredFields α) (model : LegalModel α)
    (decodeRecord : String → Option α) (text : String) : Option (List Lean.Name) :=
  (decodeRecord text).map (shape.matching model.expected)

/-- AI: Derive a review binding from a typed field or expression of the same
polymorphic model. The projection is authored once; the exporter infers its type. -/
def ReviewTypeBinding.projectAtType {Model Value : Type → Type}
    (model : ∀ Instant : Type, Model Instant) (select : ∀ {Instant : Type}, Model Instant → Value Instant) :
    ReviewTypeBinding :=
  .termAtType fun Instant => select (model Instant)

/-- AI: The same subject/property projection when the fields need no instant parameter. -/
def ReviewTypeBinding.property (model : Model) (subject : Model → Subject) (select : Model → Property) :
    ReviewTypeBinding :=
  .term (CnLaw.Objects.PropertyAttribution.mk (subject model) (select model))

/-- AI: One source-bound sentence model. Its typed syntax projections inherit
the source and interpretation of the sentence supplied by the caller. -/
structure BoundSentenceSyntax (Sentence : Type → Type) (Subject : Type) where
  model : ∀ Instant : Type, LegalModel (Sentence Instant)
  subject : ∀ {Instant : Type}, Sentence Instant → Subject

def BoundSentenceSyntax.syntax (sentence : BoundSentenceSyntax Sentence Subject) :
    CnLaw.Objects.SentenceSyntax Sentence Subject :=
  ⟨fun Instant => (sentence.model Instant).expected, sentence.subject⟩

/-- AI: Project from the already selected legal model. For a historical query
use the model bound to that edition; projection does not select an edition. -/
def BoundSentenceSyntax.derive {Value : Type → Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (relation : CnLaw.Objects.SentenceSyntax Sentence Subject → ∀ Instant : Type, Value Instant) (Instant : Type) :
    LegalModel (Value Instant) :=
  ⟨(sentence.model Instant).reading, relation sentence.syntax Instant⟩

def BoundSentenceSyntax.field {Field : Type → Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) (Instant : Type) :
    LegalModel (Field Instant) :=
  sentence.derive (fun syntaxModel t => select (syntaxModel.model t)) Instant

def BoundSentenceSyntax.modification {Field : Type → Type}
    (sentence : BoundSentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) (Instant : Type) :
    LegalModel (CnLaw.Objects.PropertyAttribution Subject (Field Instant)) :=
  sentence.derive (fun syntaxModel => syntaxModel.modifies select) Instant

def BoundSentenceSyntax.coordination {Left Right : Type → Type}
    (sentence : BoundSentenceSyntax Sentence Subject)
    (left : ∀ {Instant : Type}, Sentence Instant → Left Instant)
    (right : ∀ {Instant : Type}, Sentence Instant → Right Instant) (Instant : Type) :
    LegalModel (CnLaw.Objects.PropertyCoordination Subject (Left Instant) (Right Instant)) :=
  sentence.derive (fun syntaxModel => syntaxModel.coordinates left right) Instant

/-- AI: Review consumes the derived legal model, not a second, hand-built relation. -/
def ReviewTypeBinding.sentenceField {Field : Type → Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) : ReviewTypeBinding :=
  .termAtType fun Instant => (sentence.field select Instant).expected

def ReviewTypeBinding.sentenceModification {Field : Type → Type} (sentence : BoundSentenceSyntax Sentence Subject)
    (select : ∀ {Instant : Type}, Sentence Instant → Field Instant) : ReviewTypeBinding :=
  .termAtType fun Instant => (sentence.modification select Instant).expected

def ReviewTypeBinding.sentenceCoordination {Left Right : Type → Type}
    (sentence : BoundSentenceSyntax Sentence Subject)
    (left : ∀ {Instant : Type}, Sentence Instant → Left Instant)
    (right : ∀ {Instant : Type}, Sentence Instant → Right Instant) : ReviewTypeBinding :=
  .termAtType fun Instant => (sentence.coordination left right Instant).expected

end CnLaw.LegalModel
