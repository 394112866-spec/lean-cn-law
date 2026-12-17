import Linglib.Semantics.ClauseLinking
import CnLaw.Syntax.Temporal
import CnLaw.Syntax.Sentence
import CnLaw.Kernel.LegalModel.EditionBindings

/-! AI: A clause layout consumes its ordered review components; it never reparses or copies the quotation. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- AI: A node's model and presentation are produced by the same typed projection. -/
structure GeneratedNodeModel where
  Value : Type
  model : LegalModel Value

structure LeafProjection where
  anchor : Anchor
  review : ReviewTypeBinding
  generate : ReadingTree → (Instant : Type) → Option GeneratedNodeModel

inductive Layout where
  | token (slot : Option Lean.Name := none)
  | anchored (expected : Anchor)
  | projected (projection : LeafProjection)
  | span (count : Nat)
  | phrase (kind : PhraseKind) (children : List Layout) (review : Option PhraseReview := none)
  deriving Inhabited

mutual
  def Layout.fill (layout : Layout) (tokens : List String) : Option (List Tree × List String) :=
    match layout, tokens with
    | .token slot, text :: rest => some ([.word text slot], rest)
    | .token _, [] => none
    | .anchored expected, text :: rest => some ([.word text (some expected.slot)], rest)
    | .anchored _, [] => none
    | .projected projection, text :: rest => some ([.word text (some projection.anchor.slot)], rest)
    | .projected _, [] => none
    | .span count, xs =>
      if count ≤ xs.length then some ((xs.take count).map (fun text => .word text), xs.drop count)
      else none
    | .phrase kind children note, xs => do
      let (trees, tail) ← Layout.fillList children xs
      let first :: rest := trees | none
      return ([.phrase kind first rest note], tail)
  def Layout.fillList (layouts : List Layout) (tokens : List String) :
      Option (List Tree × List String) :=
    match layouts with
    | [] => some ([], tokens)
    | first :: rest => do
      let (left, tail) ← first.fill tokens
      let (right, remaining) ← Layout.fillList rest tail
      return (left ++ right, remaining)
end

mutual
  def Layout.requiredAnchors : Layout → List Anchor
    | .anchored expected => [expected]
    | .projected projection => [projection.anchor]
    | .phrase _ children _ => Layout.requiredAnchorsList children
    | _ => []
  def Layout.requiredAnchorsList : List Layout → List Anchor
    | [] => []
    | first :: rest => first.requiredAnchors ++ Layout.requiredAnchorsList rest
end

def Layout.tree? (layout : Layout) (tokens : List String) : Option Tree := do
  let ([tree], []) ← layout.fill tokens | none
  if layout.requiredAnchors.all (fun expected =>
      tree.anchors.filter (fun anchor => anchor.slot == expected.slot) == [expected]) then
    some tree else none

mutual
  def Layout.indexedProjections (layout : Layout) (n : Nat) : Nat × List (Nat × LeafProjection) :=
    match layout with
    | .projected projection => (n + 1, [(n, projection)])
    | .token _ | .anchored _ => (n + 1, [])
    | .span count => (n + count, [])
    | .phrase _ children _ => Layout.indexedProjectionsList children n
  def Layout.indexedProjectionsList (layouts : List Layout) (n : Nat) :
      Nat × List (Nat × LeafProjection) :=
    match layouts with
    | [] => (n, [])
    | first :: rest =>
      let (k, left) := first.indexedProjections n
      let (stop, right) := Layout.indexedProjectionsList rest k
      (stop, left ++ right)
end

private def mapReviewValues (build : Nat → Component → Component)
    (n : Nat) : List (SourceComponent Component) → List (SourceComponent Component)
  | [] => []
  | x :: xs => { x with value := build n x.value } :: mapReviewValues build (n + 1) xs

private theorem mapReviewValues_keepsText (build : Nat → Component → Component)
    (n : Nat) (components : List (SourceComponent Component)) :
    (mapReviewValues build n components).map SourceComponent.text =
      components.map SourceComponent.text := by
  induction components generalizing n with
  | nil => rfl
  | cons x xs ih => simp [mapReviewValues, ih]

private theorem mapReviewValues_keepsNonempty (build : Nat → Component → Component)
    (n : Nat) (components : List (SourceComponent Component)) :
    (mapReviewValues build n components).all (fun c => !c.text.isEmpty) =
      components.all (fun c => !c.text.isEmpty) := by
  induction components generalizing n with
  | nil => rfl
  | cons x xs ih => simp [mapReviewValues, ih]

/-- AI: Install the model's generated review value at the same leaf position. Authors
supply the original review text but do not restate the leaf's semantic projection. -/
def Layout.bindReview (layout : Layout) (put : ReviewTypeBinding → Component → Component)
    (mapping : OrderedSourceMapping base Component) : OrderedSourceMapping base Component :=
  let nodes := (layout.indexedProjections 0).2
  let build := fun index component =>
    match nodes.find? (fun row => row.1 == index) with
    | some (_, projection) => put projection.review component
    | none => component
  ⟨mapReviewValues build 0 mapping.components,
    (mapReviewValues_keepsNonempty build 0 mapping.components).trans mapping.nonempty,
    congrArg String.join (mapReviewValues_keepsText build 0 mapping.components) |>.trans mapping.exactQuotation⟩

/-- AI: A reference keeps its typed value without making the containing article heterogeneous
at the type of its top-level query. -/
structure ArticleFieldUse where
  Value : Type
  reference : ClauseFieldUse Value
  slot : Lean.Name
  readingId : String
  readingLabel : String

/-- AI: A reference has an explicit anchor and belongs to one reading, not every model
sharing the same spelling. The identifier is the existing interpretation candidate's ID. -/
def ArticleFieldUse.of {Value : Type} (slot : Lean.Name)
    (reading : LegalModel (CnLaw.Interpretation.Candidate Case))
    (reference : ClauseFieldUse Value) : ArticleFieldUse :=
  ⟨Value, reference, slot, reading.expected.id, reading.reading.conclusion⟩

/-- AI: A typed subreading retained from a named candidate, not a synthetic parser interpretation. -/
structure ArticleSubreading where
  id : String
  Value : Type
  model : LegalModel Value

def ArticleSubreading.ofCandidate (model : LegalModel (CnLaw.Interpretation.Candidate Case)) :
    ArticleSubreading := ⟨model.expected.id, _, model⟩

namespace Terminology
open CnLaw.LawSource

/-- AI: Identity belongs to the declaration, not to the spelling of the word. -/
structure TermId where
  declaration : Lean.Name
  deriving DecidableEq, Repr

/-- AI: A candidate has an identity independently of each occurrence that uses it. -/
structure Candidate (Value : Type u) where
  term : TermId
  key : Lean.Name
  interpret : ConceptReading → Value

/-- AI: Bind a chosen reusable model to the current occurrence's legal reading. -/
def Candidate.bind (candidate : Candidate Value) (reading : ConceptReading) : LegalModel Value :=
  ⟨reading, candidate.interpret reading⟩

/-- AI: Bind selected models to the current source rather than importing a prior reading object. -/
def select (term : TermId) (reading : ConceptReading)
    (candidates : List (Candidate Value)) : Option (List (Lean.Name × LegalModel Value)) :=
  if candidates.any (fun candidate => candidate.term != term) ||
      (candidates.map (·.key)).eraseDups.length != candidates.length then none
  else some (candidates.map fun candidate => (candidate.key, candidate.bind reading))

/-- AI: Evaluate only the chosen models at an applicable occurrence. Never combine the results
or turn unresolved evidence into a negative answer. -/
def querySelectedAt (term : TermId) (reading : ConceptReading)
    (candidates : List (Candidate Value)) (valid : ConceptReading → Instant → Bool)
    (candidateApplies : Candidate Value → ConceptReading → Instant → Bool)
    (query : Value → Instant → Option Answer) (now : Instant) :
    Option (List (Lean.Name × Option Answer)) :=
  if valid reading now then
    (select term reading candidates).map fun selected =>
      (candidates.zip selected).map fun (candidate, key, model) =>
        (key, if candidateApplies candidate reading now then query model.expected now else none)
  else none

/-- AI: Witness a substantive difference with one shared fact situation and reading context.
Both outcomes must be known; an unevaluated or unknown result is not a counterexample. -/
structure DifferenceEvidence where
  Value : Type
  Facts : Type
  Instant : Type
  Answer : Type
  baseline : Candidate Value
  proposed : Candidate Value
  reading : ConceptReading
  facts : Facts
  instant : Instant
  applicable : ConceptReading → Instant → Facts → Bool
  query : Value → Instant → Facts → Option Answer
  before : Answer
  after : Answer
  sameTerm : baseline.term = proposed.term
  distinctModels : baseline.key ≠ proposed.key
  inScope : applicable reading instant facts = true
  beforeKnown : query (baseline.bind reading).expected instant facts = some before
  afterKnown : query (proposed.bind reading).expected instant facts = some after
  different : before ≠ after

/-- AI: Reuse the occurrence's evaluator and applicability conditions for every comparison. -/
structure QueryContext (Value Facts Instant Answer : Type) where
  reading : ConceptReading
  applies : ConceptReading → Instant → Facts → Bool
  candidateApplies : Candidate Value → ConceptReading → Instant → Facts → Bool
  evaluate : Value → Instant → Facts → Option Answer

/-- AI: Unknown is not an alternative known answer. -/
def knownDifference (left right : Option Answer) : Prop :=
  match left, right with
  | some a, some b => a ≠ b
  | _, _ => False

/-- AI: The author supplies a single fact witness and a proof about the existing two models. -/
def QueryContext.distinguish {Value Factual Instant Answer : Type}
    (context : QueryContext Value Factual Instant Answer)
    (prior proposed : Candidate Value) (atTime : Instant) (facts : Factual)
    (evidence : prior.term = proposed.term ∧ prior.key ≠ proposed.key ∧
      (context.applies context.reading atTime facts &&
        context.candidateApplies prior context.reading atTime facts &&
        context.candidateApplies proposed context.reading atTime facts) = true ∧
      knownDifference
        (context.evaluate (prior.bind context.reading).expected atTime facts)
        (context.evaluate (proposed.bind context.reading).expected atTime facts)) :
    DifferenceEvidence :=
  match first : context.evaluate (prior.bind context.reading).expected atTime facts,
      second : context.evaluate (proposed.bind context.reading).expected atTime facts with
  | some a, some b =>
    ⟨Value, Factual, Instant, Answer, prior, proposed, context.reading, facts, atTime,
      (fun reading instant facts => context.applies reading instant facts &&
        context.candidateApplies prior reading instant facts &&
        context.candidateApplies proposed reading instant facts),
      context.evaluate, a, b, evidence.1, evidence.2.1,
      evidence.2.2.1, first, second, by simpa [first, second, knownDifference] using evidence.2.2.2⟩
  | none, _ => False.elim (by simpa [first, knownDifference] using evidence.2.2.2)
  | _, none => False.elim (by
      have broken := evidence.2.2.2
      simp [first, second, knownDifference] at broken)

/-- AI: Only the provenance of a type-checked counterexample enters author discovery. -/
structure DifferenceLink where
  private mk ::
  baseline : Lean.Name
  proposed : Lean.Name
  term : TermId
  source : SourceText

def DifferenceEvidence.link (proof : DifferenceEvidence) : DifferenceLink :=
  ⟨proof.baseline.key, proof.proposed.key, proof.proposed.term, proof.reading.source⟩

/-- AI: The catalogue carries the named model and its authored scope, not another model instance. -/
structure Offer where
  declaration : Lean.Name
  proposal : String
  comparedWith : List Lean.Name := []
  distinction : String := ""
  evidence : List DifferenceLink := []

/-- AI: Register counterexamples with the model, deriving the comparison list from the proofs. -/
def Offer.withDifferences (proposal distinction : String) (first : DifferenceEvidence)
    (further : List DifferenceEvidence := []) : Offer :=
  let proofs := first :: further
  ⟨first.proposed.key, proposal, proofs.map (·.baseline.key), distinction, proofs.map DifferenceEvidence.link⟩

/-- AI: One discovery record, retaining precise origin independently of its later uses. -/
structure Entry where
  term : TermId
  spelling : String
  source : SourceText
  firstToken : Nat
  tokenCount : Nat
  declaresTerm : Bool
  models : List Offer
  recordedWindows : List (String × Option CnLaw.TemporalValidity.ProvisionWindow) := []

/-- AI: Entry dates come from the editions actually retained by the authored sentence.
Missing or invalid edition evidence remains unknown. The window is textual validity,
not proof that a competing reading is legally applicable. -/
def Entry.withRetainedWindows [DecidableEq Edition] (family : CnLaw.Edition.Family Edition)
    (evidence : List (CnLaw.Edition.WindowEvidence Edition)) (retained : List Edition)
    (entry : Entry) : Entry :=
  { entry with recordedWindows := retained.map fun edition =>
      match family.reference? edition with
      | none => ("", none)
      | some ref => (ref.key, (family.windowFor? evidence ref).filter (·.validInterval)) }

/-- AI: Discovery does not filter on adoption; source validity belongs to each use. -/
def candidates (index : List Entry) (term : TermId) : List (Offer × Entry) :=
  index.flatMap fun entry =>
    if entry.term == term then entry.models.map (·, entry) else []

/-- AI: Exact spellings locate distinct owning terms; shared text does not merge legal identities. -/
def lookup (index : List Entry) (spelling : String) : List (Entry × List (Offer × Entry)) :=
  (index.filter fun entry => entry.declaresTerm && entry.spelling == spelling).map fun entry =>
    (entry, candidates index entry.term)

private def formatLocation (source : SourceText) : String :=
  let p := source.provision
  p.registeredKey?.getD (s!"{repr p.law}:{p.edition}:{p.article.key}:{p.paragraph}")

/-- AI: An author sees the number of candidates, qualified names and their exact law-source position. -/
def describe (index : List Entry) (spelling : String) : String :=
  match lookup index spelling with
  | [] => s!"未登记术语：{spelling}"
  | meanings => String.intercalate "\n\n" <| meanings.map fun (entry, offers) =>
    let heading := s!"{entry.spelling} · {entry.term.declaration} · {formatLocation entry.source}"
    let listing := offers.map fun (offer, origin) =>
      s!"  {offer.declaration} · {formatLocation origin.source} · {offer.proposal}"
    String.intercalate "\n" (s!"{heading} · {offers.length} 个候选" :: listing)

private def windowJson (item : String × Option CnLaw.TemporalValidity.ProvisionWindow) : Lean.Json :=
  Lean.Json.mkObj [("edition", Lean.toJson item.1),
    ("window", match item.2 with
      | none => .null
      | some window => Lean.Json.mkObj [
        ("from", Lean.toJson window.begins),
        ("until", Lean.toJson (window.ending.map Prod.fst))])]

/-- AI: The editor-side index is data, not a Lean import required by any formalized article. -/
def toJson (index : List Entry) : Lean.Json :=
  let offerJson (offer : Offer) (origin : Entry) := Lean.Json.mkObj [
    ("model", toString offer.declaration |> Lean.toJson),
    ("proposal", Lean.toJson offer.proposal),
    ("comparedWith", Lean.toJson (offer.comparedWith.map toString)),
    ("distinction", Lean.toJson offer.distinction),
    ("differenceProofs", .arr (offer.evidence.map fun proof => Lean.Json.mkObj [
      ("baseline", Lean.toJson (toString proof.baseline)),
      ("proposed", Lean.toJson (toString proof.proposed)),
      ("term", Lean.toJson (toString proof.term.declaration)),
      ("source", Lean.toJson (formatLocation proof.source))]).toArray),
    ("source", Lean.toJson (formatLocation origin.source)),
    ("recordedWindows", .arr (origin.recordedWindows.map windowJson).toArray),
    ("quotation", Lean.toJson origin.source.quotation),
    ("firstToken", Lean.toJson origin.firstToken), ("tokenCount", Lean.toJson origin.tokenCount)]
  Lean.Json.arr <| ((index.filter (·.declaresTerm)).map fun entry => Lean.Json.mkObj [
    ("id", Lean.toJson (toString entry.term.declaration)), ("term", Lean.toJson entry.spelling),
    ("source", Lean.toJson (formatLocation entry.source)),
    ("recordedWindows", .arr (entry.recordedWindows.map windowJson).toArray),
    ("quotation", Lean.toJson entry.source.quotation),
    ("firstToken", Lean.toJson entry.firstToken), ("tokenCount", Lean.toJson entry.tokenCount),
    ("models", .arr ((candidates index entry.term).map fun (offer, origin) => offerJson offer origin).toArray)
  ]).toArray

initialize indexTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `terminology_projection "Index a clause's declared terms and candidate models"

end Terminology

/-- AI: The single authored tree carries each token, typed object or projection,
and its human review annotation exactly once. The flat review order is derived. -/
inductive ClauseTree (Component : Type u) where
  | word (component : SourceComponent Component)
  | named (anchor : Anchor) (component : SourceComponent Component) (fields : List Lean.Name := [])
  | citing (anchor : Anchor) (component : SourceComponent Component)
      (resolve : CnLaw.LawSource.SourceText → List ArticleFieldUse)
  | projected (projection : Layout) (component : SourceComponent Component)
  | terminology (node : ClauseTree Component) (term : Terminology.TermId)
      (declaresTerm : Bool) (models : List Terminology.Offer)
  | editionReview (node : ClauseTree Component)
      (choose : CnLaw.LawSource.SourceText → SourceComponent Component → Option (SourceComponent Component))
      (retained : CnLaw.LawSource.SourceText → List ArticleSubreading := fun _ => [])
  | phrase (kind : PhraseKind) (description : String) (children : List (ClauseTree Component))
      (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
      (scope : List (String × String) := [])
  | linked (relation : Clause.Linking) (kind : PhraseKind) (description : String)
      (children : List (ClauseTree Component)) (supporting focal : Option Nat)

/-- AI: An edition can select a checked child, an explicitly absent child, or no unique
registered alternative. An unresolved child must never be treated as absent. -/
abbrev RetainedNode (Edition : Type) (Component : Type u) :=
  Edition → Option (Option (ClauseTree Component))

structure RetainedNode.Branch (Edition : Type) (Component : Type u) where
  first : Edition
  through : Option Edition
  node : Option (ClauseTree Component)

def RetainedNode.fixed (node : ClauseTree Component) : RetainedNode Edition Component :=
  fun _ => some (some node)

/-- AI: Use the same registered range semantics as an article or sentence. The
explicit end may not leap over a gap of unverified edition windows. -/
def RetainedNode.byEdition [DecidableEq Edition] (defaults : CnLaw.Edition.ArticleDefaults Edition)
    (branches : List (RetainedNode.Branch Edition Component)) : RetainedNode Edition Component :=
  let family := defaults.family
  let ranges : List (Option (List Edition) × Option (ClauseTree Component)) :=
    branches.map fun branch =>
      let editions := match branch.through with
        | none => some (family.recordedFrom defaults.windows branch.first)
        | some last => do
          let interval ← family.between? branch.first last
          let _ ← family.retainedWindow? defaults.windows interval
          some interval
      (editions, branch.node)
  fun edition =>
    if ranges.any (fun (editions, _) => (editions.getD []).isEmpty) then none
    else match ranges.filter (fun (editions, _) => (editions.getD []).contains edition) with
      | [(_, child)] => some child
      | _ => none

/-- AI: Assemble the children only after the edition is resolved, so coordinates
and review annotations come from the selected subtree, not the preceding one. -/
def RetainedNode.phrase (kind : PhraseKind) (description : String)
    (children : List (RetainedNode Edition Component))
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : RetainedNode Edition Component :=
  fun edition => do
    let selected ← children.mapM (fun child => child edition)
    some (some (.phrase kind description (selected.filterMap id) model examples scope))

/-- AI: A typed phrase composes meaning and review syntax from the same operands.
The semantic projection does not reparse the words or use their display labels. -/
structure ComposedPhrase (Component : Type u) (Value : Type v) where
  syntaxTree : ClauseTree Component
  value : Value

def ComposedPhrase.word (value : Value)
    (render : Value → SourceComponent Component) : ComposedPhrase Component Value :=
  ⟨.word (render value), value⟩

def ComposedPhrase.binary (kind : PhraseKind) (description : String)
    (left : ComposedPhrase Component Left) (right : ComposedPhrase Component Right)
    (compose : Left → Right → Value) : ComposedPhrase Component Value :=
  ⟨.phrase kind description [left.syntaxTree, right.syntaxTree],
    compose left.value right.value⟩

/-- AI: The alternatives have equal syntactic status; the connective remains in source order. -/
def ComposedPhrase.alternatives (description : String)
    (left : ComposedPhrase Component Left) (connective : ClauseTree Component)
    (right : ComposedPhrase Component Right) (join : Left → Right → Value) :
    ComposedPhrase Component Value :=
  ⟨.linked .disjunction .coordination description [left.syntaxTree, connective, right.syntaxTree]
      none none,
    join left.value right.value⟩

/-- AI: Keep the condition and consequence in one tree. Indices are positions
among the immediate children, including authored markers and punctuation. -/
def ComposedPhrase.conditional (description : String)
    (leading : List (ClauseTree Component)) (condition : ComposedPhrase Component Condition)
    (separator : List (ClauseTree Component)) (consequence : ComposedPhrase Component Consequence)
    (trailing : List (ClauseTree Component)) (assemble : Condition → Consequence → Value) :
    ComposedPhrase Component Value :=
  ⟨.linked .conditional .sentence description
      (leading ++ [condition.syntaxTree] ++ separator ++ [consequence.syntaxTree] ++ trailing)
      (some leading.length) (some (leading.length + 1 + separator.length)),
    assemble condition.value consequence.value⟩

mutual
  def ClauseTree.layout : ClauseTree Component → Layout
    | .word _ => .token
    | .named anchor _ _ | .citing anchor _ _ => .anchored anchor
    | .projected projection _ => projection
    | .editionReview node _ _ | .terminology node _ _ _ => node.layout
    | .phrase kind description children model examples scope =>
      .phrase kind (ClauseTree.layouts children) (some ⟨description, model, examples, scope⟩)
    | .linked _ kind description children _ _ =>
      .phrase kind (ClauseTree.layouts children) (some ⟨description, none, [], []⟩)
  def ClauseTree.layouts : List (ClauseTree Component) → List Layout
    | [] => []
    | first :: rest => first.layout :: ClauseTree.layouts rest
end

mutual
  def ClauseTree.components : ClauseTree Component → List (SourceComponent Component)
    | .word component | .named _ component _ | .projected _ component | .citing _ component _ => [component]
    | .editionReview node _ _ | .terminology node _ _ _ => node.components
    | .phrase _ _ children _ _ _ | .linked _ _ _ children _ _ => ClauseTree.componentsList children
  def ClauseTree.componentsList : List (ClauseTree Component) → List (SourceComponent Component)
    | [] => []
    | first :: rest => first.components ++ ClauseTree.componentsList rest
end

mutual
  def ClauseTree.references (source : CnLaw.LawSource.SourceText) : ClauseTree Component → List ArticleFieldUse
    | .citing _ _ resolve => resolve source
    | .editionReview node _ _ | .terminology node _ _ _ => node.references source
    | .phrase _ _ children _ _ _ | .linked _ _ _ children _ _ => ClauseTree.referencesList source children
    | _ => []
  def ClauseTree.referencesList (source : CnLaw.LawSource.SourceText) :
      List (ClauseTree Component) → List ArticleFieldUse
    | [] => []
    | first :: rest => first.references source ++ ClauseTree.referencesList source rest
end

mutual
  /-- AI: Traverse the actual source tree so a phrase exports its own text and span. -/
  def ClauseTree.termEntries (source : CnLaw.LawSource.SourceText) (first : Nat) :
      ClauseTree Component → Nat × List Terminology.Entry
    | .terminology node term declares models =>
      let (last, inner) := node.termEntries source first
      let spelling := String.join (node.components.map SourceComponent.text)
      (last, ⟨term, spelling, source, first, last - first, declares, models, []⟩ :: inner)
    | .editionReview node _ _ => node.termEntries source first
    | .phrase _ _ children _ _ _ | .linked _ _ _ children _ _ =>
      ClauseTree.termEntriesList source first children
    | _ => (first + 1, [])
  def ClauseTree.termEntriesList (source : CnLaw.LawSource.SourceText) (first : Nat) :
      List (ClauseTree Component) → Nat × List Terminology.Entry
    | [] => (first, [])
    | node :: rest =>
      let (next, entries) := node.termEntries source first
      let (last, tail) := ClauseTree.termEntriesList source next rest
      (last, entries ++ tail)
end

/-- AI: Edition-specific presentation is placed at the node that supplies it.
A policy can change its bindings and review prose, never the source text. -/
abbrev EditionReviewPolicy (Component : Type u) :=
  CnLaw.LawSource.SourceText → SourceComponent Component → Option (SourceComponent Component)

private structure IndexedEditionReview (Component : Type u) where
  first : Nat
  last : Nat
  present : EditionReviewPolicy Component
  retained : CnLaw.LawSource.SourceText → List ArticleSubreading

mutual
  private def ClauseTree.indexedEditionReviews {Component : Type u} (first : Nat) :
      ClauseTree Component → Nat × List (IndexedEditionReview Component)
    | .terminology node _ _ _ => node.indexedEditionReviews first
    | .editionReview node policy retained =>
      let (last, inner) := node.indexedEditionReviews first
      (last, inner ++ [⟨first, last, policy, retained⟩])
    | .phrase _ _ children _ _ _ | .linked _ _ _ children _ _ => ClauseTree.indexedEditionReviewsList first children
    | _ => (first + 1, [])
  private def ClauseTree.indexedEditionReviewsList {Component : Type u} (first : Nat) :
      List (ClauseTree Component) → Nat × List (IndexedEditionReview Component)
    | [] => (first, [])
    | node :: rest =>
      let (next, head) := node.indexedEditionReviews first
      let (last, tail) := ClauseTree.indexedEditionReviewsList next rest
      (last, head ++ tail)
end

/-- AI: The same word-level edition policy supplies its separately auditable readings.
The ordered source layout provides the coordinate, not the displayed text. -/
def ClauseTree.editionSubreadings (tree : ClauseTree Component)
    (source : CnLaw.LawSource.SourceText) : List (Nat × ArticleSubreading) :=
  (tree.indexedEditionReviews 0).2.flatMap fun range =>
    if range.first + 1 = range.last then (range.retained source).map (range.first, ·) else []

def ClauseTree.adaptReview {Component : Type u} (tree : ClauseTree Component) (components : List (SourceComponent Component))
    (source : CnLaw.LawSource.SourceText) : List (SourceComponent Component) :=
  let policies := (tree.indexedEditionReviews 0).2
  if policies.isEmpty then components else
    components.zipIdx.filterMap fun (component, index) => do
      let selected ← policies.foldl
        (fun current policy =>
          if policy.first ≤ index && index < policy.last then current.bind (policy.present source) else current)
        (some component)
      return { selected with text := component.text }

/-- AI: Only source-backed candidates may be reattached to a retained version.
The typed pair is attached here, not copied into the word's review value. -/
def ClauseTree.retainedCandidates {Component : Type u} {Case : Type}
    (node : ClauseTree Component)
    (inForce : CnLaw.LawSource.SourceText → Case → Prop)
    (first second : LegalModel (CnLaw.Interpretation.Candidate Case))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  let choices := fun source =>
    if context source then
      candidateAtRetainedSource? inForce source first |>.bind fun a =>
        (candidateAtRetainedSource? inForce source second).map fun b => (a, b)
    else none
  .editionReview node
    (fun source component =>
      if context source then
        match choices source with
        | some _ => some component
        | none => none
      else some (withoutContext component))
    (fun source => match choices source with
      | some (a, b) => [.ofCandidate a, .ofCandidate b]
      | none => [])

/-- AI: Bind a reference to the particular retained reading that uses it,
without making the author reconstruct the candidate or its citation object. -/
def ClauseTree.retainedCitingCandidates {Component : Type u} {Case Value : Type}
    (anchor : Anchor) (word : SourceComponent Component)
    (inForce : CnLaw.LawSource.SourceText → Case → Prop)
    (resolve : CnLaw.LawSource.SourceText → Option (ClauseFieldUse Value))
    (first second : LegalModel (CnLaw.Interpretation.Candidate Case))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  ClauseTree.retainedCandidates
    (.citing anchor word (fun source =>
      match candidateAtRetainedSource? inForce source first, resolve source with
      | some reading, some reference => [ArticleFieldUse.of anchor.slot reading reference]
      | _, _ => []))
    inForce first second context withoutContext

/-- AI: Edition-dependent explanation scope is attached to the relevant node. -/
def ClauseTree.scopeInContext {Component : Type u} (node : ClauseTree Component)
    (context : CnLaw.LawSource.SourceText → Bool)
    (withoutContext : List ReviewScopeFacet) : ClauseTree Component :=
  .editionReview node fun source component =>
    some (if context source then component else { component with scopeFacets := withoutContext })

mutual
  private def ClauseTree.offersField (slot field : Lean.Name) : ClauseTree Component → Bool
    | .named anchor _ fields => anchor.slot == slot && fields.contains field
    | .editionReview node _ _ | .terminology node _ _ _ => node.offersField slot field
    | .phrase _ _ children _ _ _ | .linked _ _ _ children _ _ => ClauseTree.anyOffersField slot field children
    | _ => false
  private def ClauseTree.anyOffersField (slot field : Lean.Name) : List (ClauseTree Component) → Bool
    | [] => false
    | first :: rest => first.offersField slot field || ClauseTree.anyOffersField slot field rest
end

/-- AI: Bind the word, its typed projection and the sentence history at the target declaration. -/
structure AnchoredClauseField (Model Value : Type) where
  private mk ::
  field : ClauseField Model Value
  origin : CnLaw.LawSource.SourceText
  targets : List (LegalModel Model)
  span : Option (Nat × Nat)
  quotation : String

/-- AI: Only the node that declares this field can supply its anchor. -/
def ClauseTree.bindField (tree : ClauseTree Component) (anchor : Anchor)
    (field : ClauseField Model Value) (base : LegalModel Model)
    (targets : List (LegalModel Model)) : AnchoredClauseField Model Value :=
  let texts := tree.components.map SourceComponent.text
  let span := if tree.offersField anchor.slot field.name then
    (tree.layout.tree? texts).bind (·.uniqueSlotSpan? anchor.slot)
    else none
  ⟨field, base.reading.source, targets, span, String.join texts⟩

/-- AI: The citing author supplies no target geometry, field or history separately. -/
def AnchoredClauseField.resolve? (binding : AnchoredClauseField Model Value)
    (citing : CnLaw.LawSource.SourceText) (policy : FieldVersionPolicy := .sameEdition) :
    Option (ClauseFieldUse Value) := do
  let some _ := binding.span | none
  let result ← binding.field.resolve? citing policy binding.targets
  let origin := binding.origin.provision
  let target := result.target.provision
  if binding.quotation == binding.origin.quotation &&
      binding.quotation == result.target.quotation &&
      target.law == origin.law && target.article == origin.article &&
      target.paragraph == origin.paragraph then some result else none

/-- AI: Lower to existing publication/Norm interfaces without refilling any token. -/
def ClauseTree.review (tree : ClauseTree Component)
    (put : ReviewTypeBinding → Component → Component)
    (base : LegalModel Value)
    (nonempty : tree.components.all (fun leaf => !leaf.text.isEmpty) = true := by decide)
    (exactText : String.join (tree.components.map SourceComponent.text) = base.quotation := by decide)
    (_validTree : (tree.layout.tree? (tree.components.map SourceComponent.text)).isSome = true := by decide) :
    OrderedSourceMapping base Component :=
  tree.layout.bindReview put ⟨tree.components, nonempty, exactText⟩

/-- AI: This is a single typed model, its edition-specific review components and a checked tree. -/
structure ArticleSentence where
  key : Lean.Name
  Value : Type
  model : LegalModel Value
  reviewTokens : List String
  subreadings : List (Nat × ArticleSubreading)
  tree : ReadingTree
  generatedSyntaxModels : (Instant : Type) → List (Nat × GeneratedNodeModel)
  fieldUses : List ArticleFieldUse

abbrev Article (Edition : Type) := Edition → List ArticleSentence

/-- AI: Public provenance for a typed reference; the semantic value remains in its model. -/
structure FieldUseSource where
  citing : CnLaw.LawSource.SourceText
  target : CnLaw.LawSource.SourceText
  field : Lean.Name
  policy : FieldVersionPolicy
  citingSpan : Option (Nat × Nat)
  readingId : String
  readingLabel : String

structure SentenceProjection where
  key : Lean.Name
  source : CnLaw.LawSource.SourceText
  tree : Tree
  fieldUses : List FieldUseSource

/-- AI: Compiled syntax rows for a review export; no separate authored source. -/
structure ArticleProjection where
  sentences : List SentenceProjection

def Article.projectForReview (article : Article Edition) (family : CnLaw.Edition.Family Edition) :
    ArticleProjection :=
  ⟨family.registered.flatMap fun (edition, _) => (article edition).map fun sentence =>
    ⟨sentence.key, sentence.tree.reading.source, sentence.tree.tree, sentence.fieldUses.map fun use =>
      ⟨use.reference.citing, use.reference.target, use.reference.field, use.reference.policy,
       sentence.tree.tree.uniqueSlotSpan? use.slot, use.readingId, use.readingLabel⟩⟩⟩

/-- AI: Keep typed candidates separate from the first-order geometry export.
    The source and word index make the association edition-specific. -/
structure SentenceReadingProjection where
  key : Lean.Name
  source : CnLaw.LawSource.SourceText
  subreadings : List (Nat × ArticleSubreading)

def Article.projectReadings (article : Article Edition) (family : CnLaw.Edition.Family Edition) :
    List SentenceReadingProjection :=
  family.registered.flatMap fun (edition, _) => (article edition).filterMap fun sentence =>
    if sentence.subreadings.isEmpty then none
    else some ⟨sentence.key, sentence.tree.reading.source, sentence.subreadings⟩

initialize articleProjectionTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `article_review_projection "Compile a sentence's review syntax and typed references"

/-- AI: Reuse the compiled geometry of the authored words. The equality keeps a
caller from substituting a different layout or an unchecked tree. -/
structure PreparedReviewLayout (layout : Layout) (tokens : List String) where
  tree : Option Tree
  checked : tree = layout.tree? tokens

def Layout.prepareForReview (layout : Layout) (tokens : List String) :
    PreparedReviewLayout layout tokens :=
  ⟨layout.tree? tokens, rfl⟩

/-- AI: Select using the same Versioned model and the same adapter as the generated frontend bindings. -/
def ArticleSentence.atEdition? {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) {base : LegalModel Value} (versions : Versioned Edition Value)
    (mapping : OrderedSourceMapping base Component) (layout : Layout)
    (adapt : List (SourceComponent Component) → CnLaw.LawSource.SourceText → List (SourceComponent Component))
    (edition : Edition)
    (interpretations : Component → List ArticleSubreading := fun _ => [])
    (fieldUses : CnLaw.LawSource.SourceText → List ArticleFieldUse := fun _ => [])
    (nodeReadings : CnLaw.LawSource.SourceText → List (Nat × ArticleSubreading) := fun _ => [])
    (prepared : Option (PreparedReviewLayout layout (mapping.components.map SourceComponent.text)) := none) :
    Option ArticleSentence :=
  match versions.ruleAt? edition with
  | none => none
  | some model =>
    let components := adapt mapping.components model.reading.source
    let tokens := components.map SourceComponent.text
    let tree? := match prepared with
      | some checked =>
        if tokens == mapping.components.map SourceComponent.text then checked.tree
        else layout.tree? tokens
      | none => layout.tree? tokens
    match tree? with
    | none => none
    | some tree =>
      match ReadingTree.bind? tree model.reading with
      | none => none
      | some bound =>
        let selected := nodeReadings model.reading.source ++
          (components.zipIdx.flatMap fun (component, i) =>
            (interpretations component.value).map fun sub => (i, sub))
        let generated := fun Instant => (layout.indexedProjections 0).2.filterMap fun (i, node) =>
          (node.generate bound Instant).map (fun value => (i, value))
        some ⟨key, Value, model, tokens, selected, bound, generated,
          fieldUses model.reading.source⟩

/-- AI: A varying syntax tree is bound to the independently supplied model for this exact
edition. A missing variant, wrong source, ambiguous node or changed quotation fails closed.
Changing syntax alone never carries a model or interpretation across amendments. -/
def ArticleSentence.atRetainedTree? {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) (versions : Versioned Edition Value) (syntaxAt : RetainedNode Edition Component)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option ArticleSentence :=
  match versions.ruleAt? edition, (syntaxAt edition).join with
  | some model, some authored =>
    let layout := authored.layout
    let source := model.reading.source
    let leaves := authored.adaptReview authored.components source
    let tokens := leaves.map SourceComponent.text
    match (layout.tree? tokens).bind (fun tree => ReadingTree.bind? tree model.reading) with
    | none => none
    | some bound =>
      let projections := (layout.indexedProjections 0).2
      let selected := authored.editionSubreadings source ++
        (leaves.zipIdx.flatMap fun (component, i) =>
          (interpretations component.value).map (i, ·))
      let generated := fun Instant => projections.filterMap fun (i, node) =>
        (node.generate bound Instant).map fun value => (i, value)
      some ⟨key, Value, model, tokens, selected, bound, generated, authored.references source⟩
  | _, _ => none

/-- AI: At publication, reject any retained edition with missing, ambiguous or
misaligned syntax. Source text and legal readings come from the typed history. -/
def ArticleSentence.checkedRetainedTree {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (versions : Versioned Edition Value) (syntaxAt : RetainedNode Edition Component)
    (_covered : versions.supported.all (fun edition =>
      family.reference? edition == versions.family.reference? edition &&
      (atRetainedTree? key versions syntaxAt edition).isSome) = true := by decide) :
    Edition → Option ArticleSentence :=
  atRetainedTree? key versions syntaxAt

/-- AI: Resolve the retained edition before constructing its sentence views. Only the
source-window operation uses day precision; the authored reading filter receives the full instant. -/
def Article.atInstant [DecidableEq Edition] (article : Article Edition)
    (family : CnLaw.Edition.Family Edition) (evidence : List (CnLaw.Edition.WindowEvidence Edition))
    (editions : List Edition) (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (readingAt : ConceptReading → Instant → Bool) (instant : Instant) : List ArticleSentence :=
  let day := clock.legalDay instant
  let validReference := fun ref =>
    match family.windowFor? evidence ref with
    | none => false
    | some window => window.validInterval && decide (window.statusAt day = .inForce)
  let active := editions.filterMap fun edition => do
    let ref ← family.reference? edition
    if validReference ref then some (edition, ref) else none
  match active with
  | [(edition, current)] => (article edition).filterMap fun clause =>
      let applies := fun reading =>
        let sourceActive := match reading.source.provision.law with
          | .registered instrument =>
            let ref : CnLaw.Edition.Reference := ⟨instrument, reading.source.provision.edition⟩
            ref == current || validReference ref
          | _ => false
        sourceActive && readingAt reading instant
      if applies clause.model.reading then
        some { clause with subreadings := clause.subreadings.filter (fun sub => applies sub.2.model.reading) }
      else none
  | _ => []

end CnLaw.Syntax

namespace CnLaw.Syntax
open Lean

open Elab Term in
elab "term_declaration_id%" : term => do
  let some name ← getDeclName? | throwError "terminology identity requires a named declaration"
  return mkApp (mkConst ``Terminology.TermId.mk) (toExpr name)

open Elab Term in
/-- AI: Aggregate only when the catalogue is queried; contributing articles never import it. -/
elab "terminology_index" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, _) =>
    if Terminology.indexTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let refs := names.toArray.map mkIdent
  elabTerm (← `(List.flatten [$refs,*])) (some (mkApp (mkConst ``List [.zero])
    (mkConst ``Terminology.Entry)))

/-- AI: Run from a scratch module importing the full library, never from a contributing article. -/
macro "#lookup_terminology " word:str : command =>
  `(#eval Terminology.describe terminology_index $word)
syntax (name := articleExportTerm) "export_term " ident &" models " term:max " => " term : term
syntax (name := articleRegisterTermModels)
  "register_term_models " term:max &" models " term:max " => " term : term
syntax "use_term " term:max " => " term : term
macro_rules
  | `(use_term $termId:term => $node:term) => `(ClauseTree.terminology $node $termId false [])

private partial def registersTermModels (tree : Syntax) : Bool :=
  tree.isOfKind `CnLaw.Syntax.articleRegisterTermModels ||
    (match tree with | .node _ _ args => args.any registersTermModels | _ => false)

macro_rules
  | `(register_term_models $termId:term models $catalogue:term => $node:term) =>
    `(ClauseTree.terminology $node $termId false $catalogue)

private partial def bindTermExports (mapping : Name) (tree : Syntax) :
    MacroM (Syntax × Array (TSyntax `command)) := do
  if tree.isOfKind `CnLaw.Syntax.articleExportTerm then
    let `(export_term $name:ident models $catalogue:term => $body:term) := (⟨tree⟩ : TSyntax `term)
      | Macro.throwErrorAt tree "invalid terminology export"
    let declaration := mkIdentFrom name (mapping ++ name.getId)
    let entry ← `(@[legal_auxiliary "AI: stable identity of this exported syntax term"]
      def $declaration : Terminology.TermId := term_declaration_id%)
    let (lowered, nested) ← bindTermExports mapping body.raw
    let lowered : TSyntax `term := ⟨lowered⟩
    let rendered ← `(ClauseTree.terminology $lowered $declaration true $catalogue)
    return (rendered.raw, #[entry] ++ nested)
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut commands := #[]
    for child in args do
      let (lowered, nested) ← bindTermExports mapping child
      children := children.push lowered
      commands := commands ++ nested
    return (.node info kind children, commands)
  | other => return (other, #[])

declare_syntax_cat articleSentenceSpec
declare_syntax_cat articleStaticModelSpec
syntax (name := articleNamedSource) "source_named " ident " := " term:max : term

/-- AI: A sentence may name the reading it declares for reuse by its own nodes
and by a later sentence. A named reading also exposes its retained variants for
the exact family and editions bound by this sentence. -/
private def bindNamedSource (reading : TSyntax `term) (family : TSyntax `ident) (editions : TSyntax `term)
    (articleWindows : Option ((TSyntax `ident) × (TSyntax `term)))
    (commands : Array (TSyntax `command)) :
    MacroM (TSyntax `term × Array (TSyntax `command)) := do
  let source := match reading with
    | `(($wrapped:term)) => wrapped
    | _ => reading
  if source.raw.isOfKind `CnLaw.Syntax.articleNamedSource then
    let `(source_named $name:ident := $evidence:term) := source
      | Macro.throwErrorAt reading "invalid named sentence source"
    let declaration ← `(private def $name : CnLaw.LegalModel.ConceptReading := $evidence)
    let retained := mkIdentFrom name (name.getId.str "retained")
    let history ← `(@[legal_auxiliary "AI: apply the sentence's declared retention to its source reading"]
      private def $retained : List CnLaw.LegalModel.ConceptReading :=
        CnLaw.LegalModel.Versioned.readingsForRetainedSource $family $editions $name)
    let commands := (commands.push declaration).push history
    let commands ← match articleWindows with
      | none => pure commands
      | some (registeredFamily, windows) =>
        let context := mkIdentFrom name (name.getId.str "editionContext")
        let context ← `(@[legal_auxiliary "AI: cite this named reading with its exact registered edition window"]
          private def $context
              (witnessed : (CnLaw.LegalModel.editionWindowFor? $registeredFamily $windows
                ($name).source.provision).isSome = true := by decide) :
              CnLaw.LegalModel.RequiredEditionContext :=
            ⟨($name).source, (CnLaw.LegalModel.editionWindowFor? $registeredFamily $windows
              ($name).source.provision).get witnessed⟩)
        let retainedWindow := mkIdentFrom name (name.getId.str "retainedWindow")
        let retainedWindow ← `(@[legal_auxiliary "AI: the window of the editions actually retained by this reading"]
          private def $retainedWindow
              (witnessed : (CnLaw.Edition.Family.retainedWindow? $family $windows $editions).isSome = true := by decide) :
              CnLaw.TemporalValidity.ProvisionWindow :=
            (CnLaw.Edition.Family.retainedWindow? $family $windows $editions).get witnessed)
        pure ((commands.push context).push retainedWindow)
    return (⟨name.raw⟩, commands)
  pure (reading, commands)

syntax "defining_model " ident &" returns " term " source_reading " term:max
  " assembled_value " term : articleStaticModelSpec
private partial def findGeneratedModelField (stx : Syntax) : Option Syntax :=
  if stx.isOfKind `Lean.Parser.Command.structSimpleBinder then some stx
  else stx.getArgs.findSome? findGeneratedModelField

private partial def replaceGeneratedModelFields (fields : Array Syntax) : Syntax → Syntax
  | .node info kind args =>
    if args.size == 1 && args[0]!.isOfKind `Lean.Parser.Command.structSimpleBinder then
      .node info kind fields
    else .node info kind (args.map (replaceGeneratedModelFields fields))
  | other => other

syntax "compose_model " ident &" returns " term " source_reading " term:max
  &" from_phrase " ident " : " term " := " term " with_value " term : articleStaticModelSpec
syntax "compose_model " ident &" returns " term " source_reading " term:max
  " from_nodes " ident+ " with_value " term : articleStaticModelSpec
declare_syntax_cat articleComposedField
syntax ident : articleComposedField
syntax "(" ident " at_time)" : articleComposedField
syntax "compose_model " ident (" indexed_by " ident)? " source_reading " term:max
  (" from_nodes " articleComposedField+)? : articleStaticModelSpec

/-- AI: Infer a time-dependent field's type from its already typed node. -/
abbrev composedFieldAt {Field : Type → Type} (_ : (Instant : Type) → Field Instant)
    (instant : Type) : Type := Field instant
declare_syntax_cat articleNodeRole
syntax "root_field" : articleNodeRole
syntax "root_time_field" : articleNodeRole
syntax (name := articleModelWord) "model_word " (articleNodeRole)? ident " : " term:max " := " term:max
  (" at_slot " term:max (" exposes " ident)?)? (" as_value " ident)? " => " term : term

/-- AI: Lift the one typed payload of a named word before elaborating its parent.
The renderer stays in place and consumes that same payload. A missing or reused
name is rejected rather than guessed from the visible text. -/
private partial def bindModelWord (slot : Name) (bound : TSyntax `ident) (tree : Syntax) :
    MacroM (Syntax × List (TSyntax `term × TSyntax `term)) := do
  if tree.isOfKind `CnLaw.Syntax.articleModelWord then
    let `(model_word $[$role:articleNodeRole]? $name:ident : $ty:term := $value:term $[at_slot $anchor:term $[exposes $field:ident]?]? $[as_value $arg:ident]? => $render:term) :=
      (⟨tree⟩ : TSyntax `term) | Macro.throwErrorAt tree "invalid named model word"
    if name.getId == slot then
      let arg := arg.getD name
      let lowered ← match anchor, field.join with
        | some anchor, some field => `(ClauseTree.named $anchor (let $arg := $bound; $render) [``$field])
        | some anchor, none => `(ClauseTree.named $anchor (let $arg := $bound; $render))
        | none, _ => `(ClauseTree.word (let $arg := $bound; $render))
      return (lowered.raw, [(ty, value)])
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut declarations := []
    for child in args do
      let (child, occurrences) ← bindModelWord slot bound child
      children := children.push child
      declarations := declarations ++ occurrences
    return (.node info kind children, declarations)
  | other => return (other, [])

/-- AI: Read the named node's model role and citation together. -/
private structure NamedModelWord where
  name : TSyntax `ident
  role : Option (TSyntax `articleNodeRole)
  anchor : Option (TSyntax `term)
  field : Option (TSyntax `ident)

private partial def namedModelWords (tree : Syntax) : List NamedModelWord :=
  if tree.isOfKind `CnLaw.Syntax.articleModelWord then
    match (⟨tree⟩ : TSyntax `term) with
    | `(model_word $[$role:articleNodeRole]? $name:ident : $_ty:term := $_value:term
        $[at_slot $anchor:term $[exposes $field:ident]?]? $[as_value $_arg:ident]? => $_render:term) =>
      [⟨name, role, anchor, field.join⟩]
    | _ => []
  else match tree with
    | .node _ _ args => args.toList.flatMap namedModelWords
    | _ => []

syntax (name := articleModelPhrase) "model_phrase " ident " : " term:max " := " term:max
  " using_name " ident " => " term : term

/-- AI: Generate a phrase's display declaration from the typed payload written
at that phrase. The authored syntax keeps the heading and its review together. -/
private partial def bindModelPhrases (mapping : Name) (tree : Syntax) :
    MacroM (Syntax × Array (TSyntax `command)) := do
  if tree.isOfKind `CnLaw.Syntax.articleModelPhrase then
    let `(model_phrase $name:ident : $ty:term := $value:term using_name $arg:ident => $body:term) :=
      (⟨tree⟩ : TSyntax `term) | Macro.throwErrorAt tree "invalid typed phrase"
    let bound := mkIdentFrom name (mapping ++ name.getId)
    let declaration ← `(@[legal_auxiliary "AI: type-checked payload of a syntax phrase"]
      def $bound : $ty := $value)
    let (body, nested) ← bindModelPhrases mapping body.raw
    let body : TSyntax `term := ⟨body⟩
    let rendered ← `(let $arg := ``$bound; $body)
    return (rendered.raw, #[declaration] ++ nested)
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut commands := #[]
    for child in args do
      let (lowered, nested) ← bindModelPhrases mapping child
      children := children.push lowered
      commands := commands ++ nested
    return (.node info kind children, commands)
  | other => return (other, #[])

syntax "syntax_clause " term (" subreadings_by " term)? (" syntax_bindings " term)? " => " command : articleSentenceSpec
declare_syntax_cat articleEditionScope
syntax " at " "." &"retained " term " in " ident : articleEditionScope
syntax " retained_from " term:max (&" through " term:max)? : articleEditionScope
syntax (name := articleTreeSpec) "syntax_tree " ident " : " term
  (" deriving_model " ident " (" ident " : " term ")" &" returns " term
    " source_reading " term " from_nodes " ident+ " with_value " term (" review_at " term:max)?)?
  (articleStaticModelSpec)?
  (" of " term:max)? (articleEditionScope)?
  " history_as " ident (" aliases_by_edition " term)?
  (&" review_using " term:max)?
  (" with_review_adapter " ident)? (" subreadings_by " term)? (" syntax_bindings " term)?
  (" field_references " term)? (" review_norm_structure " ident " for " ident)?
  " := " term : articleSentenceSpec
syntax (name := articleTimelineSpec) "syntax_tree " ident " : " term
  " using_history " term:max " := " term : articleSentenceSpec

/-- AI: An alternative starts at the same retained_from boundary as a sentence;
the outer tree supplies its edition family. Use 'absent' only for an actual insertion/removal. -/
syntax "node_version " "retained_from " term:max (&" through " term:max)? " => " term : term
syntax "node_version " "retained_from " term:max (&" through " term:max)? &" absent" : term

macro_rules
  | `(node_version retained_from $first:term $[through $last:term]? absent) => do
    let ending ← match last with
      | none => `(none)
      | some last => `(some $last)
    `(RetainedNode.Branch.mk $first $ending none)
  | `(node_version retained_from $first:term $[through $last:term]? => $node:term) => do
    let ending ← match last with
      | none => `(none)
      | some last => `(some $last)
    `(RetainedNode.Branch.mk $first $ending (some $node))

syntax "syntax_context " "{" command* "}" : articleSentenceSpec
syntax (name := formalizedArticleCmd) "formalized_article " ident
  (" retained_from " term:max (&" through " term:max)? (" in " ident " with_windows " term)?)?
  (" history_suffixes " term:max)? " where " articleSentenceSpec+ : command

/-- AI: The same retained_from rule is used for an article and for a sentence override. -/
private def retainedEditionsTerm (family : TSyntax `ident) (windows first : TSyntax `term)
    (last : Option (TSyntax `term)) : MacroM (TSyntax `term) :=
  match last with
  | some last => `(CnLaw.Edition.Family.between $family $first $last)
  | none => `(CnLaw.Edition.Family.recordedFrom $family $windows $first)

/-- AI: Keep published clause names while assembling one authored article. Generated ordered
mappings and the grouped query share the same history, components, and version adapter. -/
macro_rules
  | `(formalized_article $name:ident
      $[retained_from $first:term $[through $last:term]? $[in $retainedFamily:ident with_windows $windows:term]?]?
      $[history_suffixes $suffixes:term]? where $items:articleSentenceSpec*) => do
    let mut commands : Array (TSyntax `command) := #[]
    -- AI: Without explicit compatibility inputs, resolve the single declaration
    -- from the authored namespace, not by searching or guessing an instrument.
    let explicitFamily := retainedFamily.join
    let explicitWindows := windows.join
    let (retainedFamily, windows, defaultSuffixes) ← match first, explicitFamily, explicitWindows with
      | some _, none, none =>
        let defaults := mkIdentFrom name (Name.mkSimple "articleEditionDefaults")
        let family := mkIdentFrom name (name.getId.str "editionFamily")
        commands := commands.push (← `(@[legal_auxiliary "AI: reference to the registered article edition family"]
          private def $family := CnLaw.Edition.ArticleDefaults.family $defaults))
        let windows ← `(CnLaw.Edition.ArticleDefaults.windows $defaults)
        let suffixes ← `(CnLaw.Edition.ArticleDefaults.historySuffixes $defaults)
        pure (some family, some windows, some suffixes)
      | _, family, windows => pure (family, windows, none)
    let articleWindows := retainedFamily.bind fun family => windows.map (family, ·)
    let suffixes := suffixes.orElse fun _ => defaultSuffixes
    let declared := mkIdentFrom name (name.getId.str "retainedEditions")
    if let (some first, some family, some evidence) := (first, retainedFamily, windows) then
      let window := mkIdentFrom name (name.getId.str "retainedWindow")
      let retained ← retainedEditionsTerm family evidence first last.join
      commands := commands.push (← `(def $declared := $retained))
      commands := commands.push (← `(def $window :=
        CnLaw.Edition.Family.retainedWindow $family $evidence $declared))
      let sourceWindow := mkIdentFrom name (name.getId.str "sourceWindow")
      commands := commands.push (← `(@[legal_auxiliary "AI: exact delegated windows for the article's source references"]
        def $sourceWindow := CnLaw.LegalModel.editionWindowFor? $family $evidence))
      let sourceInForceAt := mkIdentFrom name (name.getId.str "sourceInForceAt")
      commands := commands.push (← `(@[legal_auxiliary "AI: retained article evidence at the case's legal day"]
        def $sourceInForceAt {Instant : Type} (clock : CnLaw.TemporalValidity.EditionClock Instant)
            (instant : Instant) (source : CnLaw.LawSource.SourceText) : Bool :=
          CnLaw.LegalModel.sourceInForce $sourceWindow
            (clock.legalDay instant) source))
    let mut clauseCommands : Array (TSyntax `command) := #[]
    let mut reviewFamily : Option (TSyntax `ident) := none
    let mut views : Array (TSyntax `term) := #[]
    for item in items do
      match item with
      | `(articleSentenceSpec| syntax_context { $context:command* }) =>
        commands := commands ++ context
      | `(articleSentenceSpec| syntax_tree $mapping:ident : $component:term using_history $history:term := $tree:term) =>
        let some family := retainedFamily |
          Macro.throwErrorAt item "a versioned syntax tree requires the article's registered edition family"
        if reviewFamily.isNone then reviewFamily := some family
        let authored := mkIdentFrom mapping (mapping.getId.str "syntax")
        let view := mkIdentFrom mapping (mapping.getId.str "atEdition")
        let key := quote mapping.getId
        clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: a checked edition-varying sentence tree"]
          def $authored := ($tree : RetainedNode _ $component)))
        clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: publish the unique source-aligned variant"]
          def $view := ArticleSentence.checkedRetainedTree $key $family $history $authored))
        views := views.push (← `($view))
      | `(articleSentenceSpec| syntax_tree $mapping:ident : $component:term
          $[deriving_model $model:ident ($instant:ident : $index:term) returns $valueType:term
            source_reading $reading:term from_nodes $temporalSlots:ident* with_value $value:term $[review_at $reviewIndex:term]?]?
          $[$staticSpec:articleStaticModelSpec]?
          $[of $existingBase:term]? $[$editionScope:articleEditionScope]?
          history_as $history:ident $[aliases_by_edition $names:term]?
          $[review_using $inlineAdapter:term]?
          $[with_review_adapter $adapter:ident]? $[subreadings_by $extract:term]?
          $[syntax_bindings $put:term]? $[field_references $refs:term]?
          $[review_norm_structure $comparison:ident for $normModel:ident]? := $tree:term) =>
        let (editions, family) ← match editionScope with
          | some scope =>
            match scope with
            | `(articleEditionScope| at .retained $editions:term in $family:ident) =>
              pure (editions, family)
            | `(articleEditionScope| retained_from $first:term $[through $last:term]?) =>
              let some (family, windows) := articleWindows |
                Macro.throwErrorAt scope "a sentence's retained_from requires the article's registered edition family"
              let editions ← retainedEditionsTerm family windows first last
              pure (editions, family)
            | _ => Macro.throwErrorAt scope "unsupported sentence edition scope"
          | none =>
            let some family := retainedFamily |
              Macro.throwErrorAt item "specify the retained editions on the article or this sentence"
            pure ((⟨declared.raw⟩ : TSyntax `term), family)
        if reviewFamily.isNone then reviewFamily := some family
        let names ← match names with
          | some explicit => pure explicit
          | none =>
            let suffixes ← match suffixes with
              | some custom => pure custom
              | none => `([])
            let stem := quote history.getId.getString!
            `(CnLaw.Edition.Family.historyAliases $family $editions $stem $suffixes)
        let mut authoredTree := tree
        let words := namedModelWords tree.raw
        let mut boundWords : Array Name := #[]
        let mut indexedRepresentative : Option (TSyntax `term) := none
        let staticBinding ← match staticSpec with
          | none => pure none
          | some spec =>
            match spec with
            | `(articleStaticModelSpec|
                defining_model $model:ident returns $ty:term source_reading $reading:term assembled_value $value:term) =>
              let (reading, withSource) ← bindNamedSource reading family editions articleWindows commands
              commands := withSource
              pure (some (model, ty, reading, value))
            | `(articleStaticModelSpec|
                compose_model $model:ident returns $ty:term source_reading $reading:term
                  from_phrase $phrase:ident : $phraseType:term := $tree:term with_value $finish:term) =>
              let (reading, withSource) ← bindNamedSource reading family editions articleWindows commands
              commands := withSource
              commands := commands.push (← `(@[legal_auxiliary "AI: typed phrase declared at its sentence entry"]
                def $phrase : ComposedPhrase $component $phraseType := $tree))
              let value ← `($finish (ComposedPhrase.value $phrase))
              pure (some (model, ty, reading, value))
            | `(articleStaticModelSpec|
                compose_model $model:ident returns $ty:term source_reading $reading:term
                  from_nodes $slots:ident* with_value $body:term) =>
              let (reading, withSource) ← bindNamedSource reading family editions articleWindows commands
              commands := withSource
              let mut value := body
              let mut boundNames : Array Name := #[]
              for slot in slots.reverse do
                if boundNames.contains slot.getId then
                  Macro.throwErrorAt slot "duplicate model input name"
                boundNames := boundNames.push slot.getId
                let bound := mkIdentFrom slot (mapping.getId ++ slot.getId)
                let (next, found) ← bindModelWord slot.getId bound authoredTree.raw
                let [(nodeType, nodeValue)] := found |
                  Macro.throwErrorAt slot "model input must name exactly one word in this syntax tree"
                authoredTree := ⟨next⟩
                boundWords := boundWords.push slot.getId
                commands := commands.push (← `(@[legal_auxiliary "AI: typed value of the named syntax node"]
                  def $bound : $nodeType := $nodeValue))
                value ← `(let $slot := $bound; $value)
              pure (some (model, ty, reading, value))
            | `(articleStaticModelSpec|
                compose_model $model:ident $[indexed_by $time:ident]? source_reading $reading:term
                  $[from_nodes $slots:articleComposedField*]?) =>
              let mut marked : Array (TSyntax `articleComposedField) := #[]
              for word in words do
                if let some marker := word.role then
                  let name := word.name
                  match marker with
                  | `(articleNodeRole| root_field) =>
                    marked := marked.push (← `(articleComposedField| $name:ident))
                  | `(articleNodeRole| root_time_field) =>
                    marked := marked.push (← `(articleComposedField| ($name:ident at_time)))
                  | _ => pure ()
              let slots ← match slots with
                | some explicit =>
                  if !marked.isEmpty then
                    Macro.throwErrorAt spec "choose either root field markers or from_nodes, not both"
                  else pure explicit
                | none =>
                  if marked.isEmpty then
                    Macro.throwErrorAt spec "mark the syntax nodes that supply the model's root fields"
                  else pure marked
              let (reading, withSource) ← bindNamedSource reading family editions articleWindows commands
              commands := withSource
              let shape := mkIdentFrom model (model.getId.str "Shape")
              let mut fields : Array Syntax := #[]
              let mut values : Array (TSyntax `term) := #[]
              let mut boundNames : Array Name := #[]
              for input in slots do
                let (slot, temporal) ← match input with
                  | `(articleComposedField| $name:ident) => pure (name, false)
                  | `(articleComposedField| ($name:ident at_time)) => pure (name, true)
                  | _ => Macro.throwErrorAt input "unsupported composed field"
                if boundNames.contains slot.getId then
                  Macro.throwErrorAt slot "duplicate model input name"
                boundNames := boundNames.push slot.getId
                let bound := mkIdentFrom slot (mapping.getId ++ slot.getId)
                let (next, found) ← bindModelWord slot.getId bound authoredTree.raw
                let [(nodeType, nodeValue)] := found |
                  Macro.throwErrorAt slot "model input must name exactly one word in this syntax tree"
                authoredTree := ⟨next⟩
                boundWords := boundWords.push slot.getId
                let (fieldType, fieldValue) ← if temporal then
                  match time with
                  | some t => pure (← `(composedFieldAt $bound $t), ← `($bound $t))
                  | none => Macro.throwErrorAt slot "a time-dependent field requires indexed_by"
                else pure (nodeType, ← `($bound))
                let one ← `(structure $shape where
                  $(slot):ident : $fieldType)
                let some binder := findGeneratedModelField one.raw |
                  Macro.throwErrorAt slot "internal error: cannot locate generated model field"
                fields := fields.push binder
                values := values.push fieldValue
                commands := commands.push (← `(@[legal_auxiliary "AI: typed value of the named syntax node"]
                  def $bound : $nodeType := $nodeValue))
              let template ← match time with
                | some t => `(@[legal_auxiliary "AI: fields generated from the typed syntax nodes"]
                     structure $shape ($t : Type) where modelFieldPlaceholder : Unit)
                | none => `(@[legal_auxiliary "AI: fields generated from the typed syntax nodes"]
                     structure $shape where modelFieldPlaceholder : Unit)
              commands := commands.push ⟨replaceGeneratedModelFields fields template.raw⟩
              let ctor := mkIdentFrom model (shape.getId.str "mk")
              match time with
              | some t =>
                commands := commands.push (← `(@[legal_model] def $model ($t : Type) :
                  LegalModel ($shape $t) := ⟨$reading, $ctor $values*⟩))
                let representative ← `($model CnLaw.TemporalValidity.Day)
                indexedRepresentative := some representative
                pure none
              | none =>
                let ty ← `($shape)
                let value ← `($ctor $values*)
                pure (some (model, ty, reading, value))
            | other => Macro.throwErrorAt other "expected a supported static model form"
        let base ← match model, instant, index, valueType, reading, value,
            staticBinding, existingBase with
          | some model, some instant, some index, some valueType, some reading, some value,
              none, none =>
            -- AI: This is only the exported representative type, not the runtime fact clock.
            let reviewIndex ← match reviewIndex.join with
              | some custom => pure custom
              | none => `(CnLaw.TemporalValidity.Day)
            let (reading, withSource) ← bindNamedSource reading family editions articleWindows commands
            commands := withSource
            let mut value := value
            let mut boundNames : Array Name := #[]
            for slot in temporalSlots.getD #[] |>.reverse do
              if boundNames.contains slot.getId then
                Macro.throwErrorAt slot "duplicate model input name"
              boundNames := boundNames.push slot.getId
              let bound := mkIdentFrom slot (mapping.getId ++ slot.getId)
              let (next, found) ← bindModelWord slot.getId bound authoredTree.raw
              let [(nodeType, nodeValue)] := found |
                Macro.throwErrorAt slot "model input must name exactly one word in this syntax tree"
              authoredTree := ⟨next⟩
              boundWords := boundWords.push slot.getId
              clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: typed value of the named syntax node"]
                def $bound : $nodeType := $nodeValue))
              value ← `(let $slot := $bound; $value)
            clauseCommands := clauseCommands.push (← `(@[legal_model] def $model ($instant : $index) :
              LegalModel $valueType := ⟨$reading, $value⟩))
            `(($model $reviewIndex))
          | none, _, _, _, _, _, some (model, ty, reading, value), none =>
            commands := commands.push (← `(@[legal_model] def $model : LegalModel $ty :=
              ⟨$reading, $value⟩))
            `($model)
          | none, _, _, _, _, _, none, some chosen => pure chosen
          | none, _, _, _, _, _, none, none =>
            let some representative := indexedRepresentative |
              Macro.throwErrorAt item "use an inline or existing clause model"
            pure representative
          | _, _, _, _, _, _, _, _ =>
            Macro.throwErrorAt item "use exactly one inline or existing clause model"
        for word in words do
          let slot := word.name
          if boundWords.contains slot.getId then continue
          let bound := mkIdentFrom slot (mapping.getId ++ slot.getId)
          let (next, found) ← bindModelWord slot.getId bound authoredTree.raw
          let [(nodeType, nodeValue)] := found |
            Macro.throwErrorAt slot "a typed word must have a unique name in this syntax tree"
          authoredTree := ⟨next⟩
          clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: typed value of the named syntax node"]
            def $bound : $nodeType := $nodeValue))
        let (loweredTree, phraseCommands) ← bindModelPhrases mapping.getId authoredTree.raw
        authoredTree := ⟨loweredTree⟩
        clauseCommands := clauseCommands ++ phraseCommands
        let (lowered, termCommands) ← bindTermExports mapping.getId authoredTree.raw
        authoredTree := ⟨lowered⟩
        clauseCommands := clauseCommands ++ termCommands
        let authored := mkIdentFrom mapping (mapping.getId.str "syntax")
        clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "定稿句法树的机器生成引用"]
          def $authored : ClauseTree $component := $authoredTree))
        if !termCommands.isEmpty || registersTermModels authoredTree.raw then
          let registered := mkIdentFrom mapping (mapping.getId.str "termEntries")
          let evidence ← match windows with | some known => pure known | none => `([])
          clauseCommands := clauseCommands.push (← `(@[terminology_projection,
              legal_auxiliary "AI: term and model discovery derived from the authored syntax node"]
            def $registered : List Terminology.Entry :=
              ((ClauseTree.termEntries ($base).reading.source 0 $authored).2).map
                (Terminology.Entry.withRetainedWindows $family $evidence $editions)))
        let legacyAdapter ← match inlineAdapter, adapter with
          | some fn, none => pure fn
          | none, some fn => pure (⟨fn.raw⟩ : TSyntax `term)
          | none, none => `(fun components _ => components)
          | _, _ => Macro.throwErrorAt item "choose one review adapter"
        let adapter := mkIdentFrom mapping (mapping.getId.str "adaptReview")
        clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: edition review projected from the syntax tree"]
          def $adapter (components : List (CnLaw.LegalModel.SourceComponent $component))
              (source : CnLaw.LawSource.SourceText) : List (CnLaw.LegalModel.SourceComponent $component) :=
            ClauseTree.adaptReview $authored ($legacyAdapter components source) source))
        let setter ← match put with
          | some fn => pure fn
          | none => `(fun _ value => value)
        let adapt ← `($adapter)
        let extract ← match extract with
          | some fn => `($fn)
          | none => `(fun _ => [])
        clauseCommands := clauseCommands.push (← `(reviewed_clause $mapping : $component of $base at .retained
          $editions in $family as $history aliases_by_edition $names with_review_adapter $adapter :=
          ClauseTree.review $authored $setter $base))
        for input in words do
          let (some anchor, some field) := (input.anchor, input.field) | continue
          let word := input.name
          let reference := mkIdentFrom word (mapping.getId.str (word.getId.getString! ++ "Ref"))
          let node := mkIdentFrom word (mapping.getId ++ word.getId)
          clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: typed citation generated by the target word"]
            def $reference :=
              let projection := clause_field $field
              have : projection.select ($base).expected = $node := rfl
              ClauseTree.bindField $authored $anchor projection $base (($history).rules)))
        if let (some comparison, some normModel) := (comparison, normModel) then
          clauseCommands := clauseCommands.push (← `(@[norm_projection]
            def $comparison : CnLaw.LegalModel.EnumerationProjection $normModel :=
              CnLaw.LegalModel.OrderedSourceMapping.sourceCompositionProjection $mapping $normModel))
        let refs ← match refs with
          | some fn => pure fn
          | none => `(fun _ => [])
        let cached := mkIdentFrom mapping (mapping.getId.str "preparedLayout")
        clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: reuse the verified text layout across retained editions"]
          private def $cached :=
            (ClauseTree.layout $authored).prepareForReview (($mapping).components.map CnLaw.LegalModel.SourceComponent.text)))
        let key := quote mapping.getId
        views := views.push (← `(fun edition =>
          ArticleSentence.atEdition? $key $history $mapping (ClauseTree.layout $authored) $adapt edition $extract
            (fun source => ClauseTree.references source $authored ++ $refs source)
            (ClauseTree.editionSubreadings $authored) (some $cached)))
      | `(articleSentenceSpec| syntax_clause $layout:term $[subreadings_by $extract:term]? $[syntax_bindings $put:term]? => $cmd:command) =>
        let extract ← match extract with
          | some fn => `($fn)
          | none => `(fun _ => [])
        match cmd with
        | `(reviewed_clause $mapping:ident : $component:term of $base:term at .retained
            $editions:term in $family:ident as $history:ident aliases_by_edition $names:term
            $[with_review_adapter $adapter:ident]? := $fields:term) =>
          let command ← match put with
            | none => pure cmd
            | some setter => `(reviewed_clause $mapping : $component of $base at .retained
                $editions in $family as $history aliases_by_edition $names $[with_review_adapter $adapter]? :=
                  Layout.bindReview $layout $setter $fields)
          commands := commands.push command
          let adapt ← match adapter with
            | some fn => `($fn)
            | none => `(fun components _ => components)
          let key := quote mapping.getId
          views := views.push (← `(fun edition =>
            ArticleSentence.atEdition? $key $history $mapping $layout $adapt edition $extract))
        | `(reviewed_clause $mapping:ident : $component:term of_temporal $base:ident at .retained
            $editions:term in $family:ident as $history:ident aliases_by_edition $names:term
            syntax_subject $subject:term := fun $sentence:ident => $fields:term) =>
          let command ← match put with
            | none => pure cmd
            | some setter => `(reviewed_clause $mapping : $component of_temporal $base at .retained
                $editions in $family as $history aliases_by_edition $names
                syntax_subject $subject := fun $sentence => Layout.bindReview $layout $setter $fields)
          commands := commands.push command
          let key := quote mapping.getId
          views := views.push (← `(fun edition =>
            ArticleSentence.atEdition? $key $history $mapping $layout (fun components _ => components) edition $extract))
        | _ => Macro.throwErrorAt cmd "expected reviewed_clause"
      | _ => Macro.throwErrorAt item "expected article sentence or scoped setup"
    let grouped ← `(@[legal_auxiliary "同一个条文的各版句法、类型化模型和定序复核字段"]
      def $name := fun edition =>
        ([$views,*]).filterMap fun clause => clause edition)
    let compiled := (commands ++ clauseCommands).push grouped
    if let some family := reviewFamily then
      let published := mkIdentFrom name (name.getId.str "reviewProjection")
      let entry ← `(@[article_review_projection] def $published : ArticleProjection :=
        Article.projectForReview $name $family)
      let readings := mkIdentFrom name (name.getId.str "readingProjection")
      let typedEntry ← `(@[legal_auxiliary "AI: per-edition typed candidates with their word coordinates"]
        def $readings : List SentenceReadingProjection := Article.projectReadings $name $family)
      return mkNullNode (compiled.push entry |>.push typedEntry)
    else
      return mkNullNode compiled

end CnLaw.Syntax
