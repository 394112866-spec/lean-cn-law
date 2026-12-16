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

end CnLaw.LegalModel
