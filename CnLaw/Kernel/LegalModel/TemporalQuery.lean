import CnLaw.Kernel.LegalModel.EditionBindings

/-! Generic temporal classification and clause-query combinators. -/
namespace CnLaw.LegalModel
open LawSource

/-- AI: Only the law source is looked up by legal day; factual records keep the
case's original instant and their own precision. -/
def sourceEvidenceAt (validity : Provision → Option TemporalValidity.ProvisionWindow)
    (clock : TemporalValidity.EditionClock Instant)
    (source : SourceText) (instant : Instant) : Bool :=
  sourceInForce validity (clock.legalDay instant) source

/-- AI: A day-indexed legal property can be reviewed at the caller's real time.
Transport the period, not the recorded facts, identity, value or citations. -/
def TemporalProperty.withLegalClock
    (property : TemporalProperty TemporalValidity.Day Subject Key Value Source)
    (clock : TemporalValidity.EditionClock Instant) : TemporalProperty Instant Subject Key Value Source :=
  property.reindex clock.legalDay

/-- AI: Verify this exact day-indexed property and its source at the caller's instant. -/
def TemporalProperty.recordedAtWithLegalClock [DecidableEq Subject] [DecidableEq Key] [DecidableEq Value]
    (property : TemporalProperty TemporalValidity.Day Subject Key Value SourceText)
    (validity : Provision → Option TemporalValidity.ProvisionWindow)
    (clock : TemporalValidity.EditionClock Instant) (instant : Instant) : Prop :=
  let recorded := property.withLegalClock clock
  (Facts.verifiedAt [recorded] (sourceEvidenceAt validity clock) recorded.subject recorded.key instant).any
    (·.value == recorded.value) = true

/-- 只给某项归类查询提供解释、判据及其法源效力；不装入其他案件事实。 -/
structure ClassificationEvidence (Instant Key : Type) (Criterion : ConceptReading → Type) where
  readingsAt : Instant → Key → List ConceptReading
  classificationsAt : Instant → (key : Key) → (reading : ConceptReading) → List (Criterion reading)
  sourceValid : SourceText → Instant → Bool

/-- AI: Evidence for querying membership in a temporally classified set.
The source clock and the actual instant stay separate; status is read from
existing temporal property facts, not inferred from a missing record. -/
structure TemporalMembershipQuery (Instant Concept Member Subject Property : Type)
    (Criterion : ConceptReading → Type) where
  instant : Instant
  clock : TemporalValidity.EditionClock Instant
  member : Member
  classification : ClassificationEvidence Instant Concept Criterion
  knownMembersAt : Instant → Option (Member → Prop)
  selectedAt : Concept → Instant → Option (SelectedReading Criterion)
  facts : Facts Instant Subject Property Member

/-- 按实际时点和明确选择验证一个集合，不把未知全集充成空集。 -/
def ClassificationEvidence.membersAt {Instant Key Member : Type} {Criterion : ConceptReading → Type}
    (evidence : ClassificationEvidence Instant Key Criterion)
    (knownMembersAt : Instant → Option (Member → Prop)) (key : Key)
    (choiceAt : Instant → Option (SelectedReading Criterion))
    (criterionModel : (reading : ConceptReading) → Criterion reading → LegalModel (Member → Prop))
    (instant : Instant) (members : Member → Prop) : Prop :=
  ∃ all : Member → Prop, knownMembersAt instant = some all ∧
    SelectedReading.holdsFor (choiceAt instant)
      ((evidence.readingsAt instant key).filter fun reading => evidence.sourceValid reading.source instant)
      (evidence.classificationsAt instant key)
      (fun reading criterion => evidence.sourceValid (criterionModel reading criterion).reading.source instant)
      (fun selected => members = fun member =>
        all member ∧ (criterionModel selected.reading selected.classification).expected member)

/-- AI: The same explicit selection and verified universe determine one member predicate. -/
theorem ClassificationEvidence.membersAt_unique {Instant Key Member : Type} {Criterion : ConceptReading → Type}
    (evidence : ClassificationEvidence Instant Key Criterion)
    (knownMembersAt : Instant → Option (Member → Prop)) (key : Key)
    (choiceAt : Instant → Option (SelectedReading Criterion))
    (criterionModel : (reading : ConceptReading) → Criterion reading → LegalModel (Member → Prop))
    (instant : Instant) {a b : Member → Prop}
    (first : evidence.membersAt knownMembersAt key choiceAt criterionModel instant a)
    (second : evidence.membersAt knownMembersAt key choiceAt criterionModel instant b) : a = b := by
  obtain ⟨all, known, chosen, choice, _, _, _, applied⟩ := first
  obtain ⟨all', known', chosen', choice', _, _, _, applied'⟩ := second
  cases Option.some.inj (known.symm.trans known')
  cases Option.some.inj (choice.symm.trans choice')
  exact applied.trans applied'.symm

/-- 任意时点上的集合相等；两个集合都须独立有据。 -/
def sourcedSetEqualityAt {Instant Member : Type} (active : Instant → Prop) (left : Instant → (Member → Prop) → Prop)
    (right : Instant → Option (Member → Prop)) (instant : Instant) : Prop :=
  active instant ∧ ∃ l r : Member → Prop, left instant l ∧ right instant = some r ∧ l = r

/-- AI: A scoped object quantifier. The domain is a resolved predicate,
not missing evidence. Its body can bind another, possibly dependent, domain. -/
inductive ScopeQuantifier where
  | universal
  | existential
  deriving DecidableEq

/-- AI: Universal quantification guards the body; existential quantification
requires a witness satisfying both the domain and the body. -/
def ScopeQuantifier.holds (quantifier : ScopeQuantifier) {α : Type u}
    (domain body : α → Prop) : Prop :=
  match quantifier with
  | .universal => ∀ subject, domain subject → body subject
  | .existential => ∃ subject, domain subject ∧ body subject

/-- AI: A norm applies to a resolved target set, with the statutory subject
scope inside that evidence boundary. Neither the witness for the target set
nor the validity test is an authored statutory quantifier. -/
def scopedConductAt {Instant Target Actor Action : Type}
    (subjectQuantifier : ScopeQuantifier) (active : Instant → Prop)
    (targets : Instant → (Target → Prop) → Prop) (eligible : Instant → Actor → Prop)
    (action : Action) (normative : Instant → Actor → Action → Target → Prop)
    (instant : Instant) : Prop :=
  active instant ∧ ∃ members : Target → Prop, targets instant members ∧
    subjectQuantifier.holds (eligible instant) (fun actor =>
      ScopeQuantifier.universal.holds members (normative instant actor action))

/-- 给定时间、对象和主体范围的全称禁止。内核不规定具体主体、行为或客体。 -/
def scopedProhibitionAt {Instant Target Actor Action : Type} (active : Instant → Prop) (targets : Instant → (Target → Prop) → Prop)
    (eligible : Instant → Actor → Prop) (action : Action)
    (prohibited : Instant → Actor → Action → Target → Prop) (instant : Instant) : Prop :=
  scopedConductAt .universal active targets eligible action prohibited instant

/-- An individual prohibition query retains unresolved actor evidence as a typed condition.
It does not invent a fact or decide whether the alleged conduct occurred. -/
def scopedCaseAt {Instant Target Actor Action Requirement : Type}
    (active : Instant → Prop) (targets : Instant → (Target → Prop) → Prop)
    (ruleAction : Action) (actorCondition : Instant → Actor → ScopeCondition Requirement)
    (instant : Instant) (actor : Actor) (action : Action) (target : Target) :
    ConditionalApplicability Requirement :=
  ⟨active instant ∧ action = ruleAction ∧ (∃ members, targets instant members ∧ members target),
    actorCondition instant actor⟩

/-- Quantify over the effective instants of the supplied source window. -/
def holdsDuring {Instant : Type} (window : TemporalValidity.ProvisionWindow)
    (clock : TemporalValidity.EditionClock Instant) (assertion : Instant → Prop) : Prop :=
  ∀ instant, window.statusAtInstant clock instant = .inForce → assertion instant

/-- AI: Read a typed field of a selected clause, retaining the verified source
and period. A missing record or a conflicting record is not a negative fact. -/
def Facts.recordedClausePropertyAt [DecidableEq Subject]
    (subject : Subject) (field : ClauseField Assertion Value) (instant : Instant)
    (assertionAt : Instant → Option Assertion) (subjectOf : Assertion → Subject)
    (period : Assertion → PropertyPeriod Instant)
    (readings : List ConceptReading) (sourceValid : SourceText → Instant → Bool) :
    Option (TemporalProperty Instant Subject Lean.Name Value SourceText) := do
  let assertion ← assertionAt instant
  let id := subjectOf assertion
  if subject != id then none else
    let records : Facts Instant Subject Lean.Name Value := readings.map fun reading =>
      ⟨id, field.name, field.select assertion, period assertion, .recorded reading.source⟩
    (Facts.readAt records sourceValid subject field.name instant).unique?

/-- AI: A competing reading narrows or widens the factual domain independently
of the clause's own condition. It is not entered as an accepted interpretation. -/
def unverifiedScopeReading (reading : ConceptReading) (id provisionId : String)
    (methods : List CnLaw.Interpretation.Method) (basis : CnLaw.Interpretation.AuthorityBasis)
    (domain condition : Case → Prop) : LegalModel (CnLaw.Interpretation.Candidate Case) :=
  ⟨reading, ⟨id, provisionId, methods, basis, .unverified, domain, fun facts => domain facts ∧ condition facts⟩⟩

/-- AI: Review a difference in the scope of one existing model. Both
applicability and its conclusion are evaluated from the same predicate. -/
def unverifiedRangeReading (reading : ConceptReading) (id provisionId sourceTitle : String)
    (methods : List CnLaw.Interpretation.Method) (range : Case → Prop) :
    LegalModel (CnLaw.Interpretation.Candidate Case) :=
  ⟨reading, ⟨id, provisionId, methods,
    { kind := .statutoryText, sourceTitle }, .unverified, range, range⟩⟩

end CnLaw.LegalModel
