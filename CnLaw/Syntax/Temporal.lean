import CnLaw.Kernel.LegalModel

/-! AI: Source-aligned syntax at a legal instant. No parser, legal model projection, or
interpretation precedence is defined here. -/
namespace CnLaw.Syntax

open CnLaw.LawSource CnLaw.LegalModel CnLaw.TemporalValidity

/-- AI: A phrase's syntactic role, not a declaration of legal effect. -/
inductive PhraseKind where
  | sentence | predicate | modifier | coordination | nominal
  deriving DecidableEq, Repr

/-- AI: One name mapping for syntactic kinds; roles are derived from the tree,
not picked by the review exporter or by matching the word. -/
def PhraseKind.reviewLabel : PhraseKind → String × String
  | .sentence => ("句子", "Sentence")
  | .predicate => ("述谓", "Predicate")
  | .modifier => ("修饰结构", "Modifier phrase")
  | .coordination => ("并列结构", "Coordination phrase")
  | .nominal => ("名词短语", "Noun phrase")

/-- AI: A phrase's own source note and optional typed Lean declaration.
No child model or reading is inherited by this annotation. -/
structure PhraseReview where
  description : String
  model : Option Lean.Name := none
  examples : List (String × Lean.Name) := []
  scope : List (String × String) := []
  deriving Repr

/-- AI: The child order is the order in the source, including function words and punctuation. -/
inductive Tree where
  | word (text : String) (slot : Option Lean.Name := none)
  | phrase (kind : PhraseKind) (first : Tree) (rest : List Tree) (review : Option PhraseReview := none)
  deriving Repr

mutual
  def Tree.tokens : Tree → List String
    | .word text _ => [text]
    | .phrase _ first rest _ => first.tokens ++ Tree.tokensList rest
  def Tree.tokensList : List Tree → List String
    | [] => []
    | first :: rest => first.tokens ++ Tree.tokensList rest
end

/-- AI: A terminal's exact position and enclosing phrases, from the outermost
phrase to the immediate parent. This is not a claim that the token is the head. -/
structure TokenSyntax where
  span : Nat × Nat
  path : List PhraseKind

mutual
  private def Tree.tokenSyntaxFrom (tree : Tree) (offset : Nat) (parents : List PhraseKind) :
      Nat × List TokenSyntax :=
    match tree with
    | .word text _ =>
      let next := offset + text.length
      (next, [⟨(offset, next), parents.reverse⟩])
    | .phrase kind first rest _ =>
      let (next, terminals) := first.tokenSyntaxFrom offset (kind :: parents)
      let (stop, later) := Tree.tokenSyntaxListFrom rest next (kind :: parents)
      (stop, terminals ++ later)

  private def Tree.tokenSyntaxListFrom (trees : List Tree) (offset : Nat) (parents : List PhraseKind) :
      Nat × List TokenSyntax :=
    match trees with
    | [] => (offset, [])
    | first :: rest =>
      let (next, terminals) := first.tokenSyntaxFrom offset parents
      let (stop, other) := Tree.tokenSyntaxListFrom rest next parents
      (stop, terminals ++ other)
end

def Tree.tokenSyntax (tree : Tree) : List TokenSyntax :=
  (tree.tokenSyntaxFrom 0 []).2

mutual
  private def Tree.slotSpans (tree : Tree) (slot : Lean.Name) (offset : Nat) :
      Nat × List (Nat × Nat) :=
    match tree with
    | .word text key =>
      let next := offset + text.length
      (next, if key == some slot then [(offset, next)] else [])
    | .phrase _ first rest _ =>
      let (next, a) := first.slotSpans slot offset
      let (last, b) := Tree.slotSpansList rest slot next
      (last, a ++ b)
  private def Tree.slotSpansList (trees : List Tree) (slot : Lean.Name) (offset : Nat) :
      Nat × List (Nat × Nat) :=
    match trees with
    | [] => (offset, [])
    | first :: rest =>
      let (next, a) := first.slotSpans slot offset
      let (last, b) := Tree.slotSpansList rest slot next
      (last, a ++ b)
end

/-- AI: Exact Unicode-scalar span; absent or ambiguous slots do not become UI marks. -/
def Tree.uniqueSlotSpan? (tree : Tree) (slot : Lean.Name) : Option (Nat × Nat) :=
  match (tree.slotSpans slot 0).2 with
  | [(a,b)] => if a < b then some (a,b) else none
  | _ => none

/-- AI: A named semantic slot and its immediate grammatical role, not inferred from the surface word. -/
structure Anchor where
  slot : Lean.Name
  role : PhraseKind
  deriving DecidableEq, Repr

mutual
  def Tree.anchors (tree : Tree) (parent : PhraseKind := .sentence) : List Anchor :=
    match tree with
    | .word _ none => []
    | .word _ (some slot) => [⟨slot, parent⟩]
    | .phrase kind first rest _ => first.anchors kind ++ Tree.anchorsList rest kind
  def Tree.anchorsList : List Tree → PhraseKind → List Anchor
    | [], _ => []
    | first :: rest, parent => first.anchors parent ++ Tree.anchorsList rest parent
end

/-- AI: An existing reading paired with a tree whose leaves reconstruct its exact quotation. -/
structure ReadingTree where
  reading : ConceptReading
  tree : Tree
  exactText : String.join tree.tokens = reading.source.quotation

/-- AI: Reuse a tree with same-text edition anchors; changed quotations are not accepted. -/
def ReadingTree.bind? (tree : Tree) (reading : ConceptReading) : Option ReadingTree :=
  if exactText : String.join tree.tokens = reading.source.quotation then
    some ⟨reading, tree, exactText⟩
  else none

/-- AI: A typed semantic projection uses a uniquely anchored slot of the expected role.
The selected reading supplies the source, not the declaration holding the field value. -/
def ReadingTree.project? (entry : ReadingTree) (slot : Lean.Name) (role : PhraseKind)
    (value : Value) : Option (LegalModel Value) :=
  match entry.tree.anchors.filter (fun anchor => anchor.slot == slot) with
  | [anchor] => if anchor.role = role then some ⟨entry.reading, value⟩ else none
  | _ => none

/-- AI: Use the repository's legal clock for the source window and give the reading policy
the original instant. Multiple matching candidates remain visible; never elect a winner. -/
def treesAt (trees : List ReadingTree)
    (windows : Provision → Option ProvisionWindow) (clock : EditionClock Instant)
    (readingAt : ConceptReading → Instant → Bool) (instant : Instant) : List ReadingTree :=
  trees.filter fun entry =>
    sourceInForce windows (clock.legalDay instant) entry.reading.source &&
      readingAt entry.reading instant

theorem treesAt_sound {trees : List ReadingTree} {windows : Provision → Option ProvisionWindow}
    {clock : EditionClock Instant} {readingAt : ConceptReading → Instant → Bool}
    {instant : Instant} {entry : ReadingTree} (h : entry ∈ treesAt trees windows clock readingAt instant) :
    entry ∈ trees ∧ sourceInForce windows (clock.legalDay instant) entry.reading.source = true ∧
      readingAt entry.reading instant = true := by
  simpa [treesAt, List.mem_filter, Bool.and_eq_true] using h

end CnLaw.Syntax
