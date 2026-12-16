import CnLaw.Syntax.Article

/-! AI: Explicit continuity of a checked syntax fragment between retained source editions.
Textual/grammatical continuity is not a proof that an interpretation survives. -/
namespace CnLaw.Syntax

/-- AI: Full ordered shape, including labeled anchors and phrase boundaries. -/
inductive ShapeMark where
  | enter (kind : PhraseKind)
  | leave
  | terminal (text : String) (slot : Option Lean.Name)
  deriving DecidableEq

mutual
  def Tree.shape : Tree → List ShapeMark
    | .word text slot => [.terminal text slot]
    | .phrase kind first rest _ => .enter kind :: (first.shape ++ Tree.shapeList rest ++ [.leave])
  def Tree.shapeList : List Tree → List ShapeMark
    | [] => []
    | first :: rest => first.shape ++ Tree.shapeList rest
end

/-- AI: A zero-based child path within one checked quotation. -/
abbrev ChildPath := List Nat

structure SyntaxFrame where
  role : PhraseKind
  child : Nat
  previous : List (List ShapeMark)
  next : List (List ShapeMark)
  deriving DecidableEq

structure Location where
  fragment : Tree
  offset : Nat
  parents : List SyntaxFrame

/-- AI: Compute the quotation offset and sibling context at the supplied path. -/
def Tree.locate? (tree : Tree) : ChildPath → Option Location
  | [] => some ⟨tree, 0, []⟩
  | child :: path => do
    let .phrase role first rest _ := tree | none
    let siblings := first :: rest
    let branch ← siblings[child]?
    let found ← branch.locate? path
    let before := siblings.take child
    let after := siblings.drop (child + 1)
    let earlier := before.foldl (fun total sibling =>
      total + (String.join sibling.tokens).length) 0
    return ⟨found.fragment, earlier + found.offset,
      ⟨role, child, before.map Tree.shape, after.map Tree.shape⟩ :: found.parents⟩

def Tree.replaceAt? (tree : Tree) (replacement : Tree) : ChildPath → Option Tree
  | [] => some replacement
  | child :: path => do
    let .phrase role first rest _ := tree | none
    let siblings := first :: rest
    let current ← siblings[child]?
    let changed ← current.replaceAt? replacement path
    let fresh :: tail := siblings.set child changed | none
    return .phrase role fresh tail

private def sameLocation (before after : CnLaw.LawSource.Provision) : Bool :=
  before.law == after.law && before.article == after.article && before.paragraph == after.paragraph

/-- AI: Rebuild only the chosen branch and bind the entire resulting tree to the next edition's
exact quotation. This does not carry over any interpretation or previous proof. -/
def ReadingTree.replaceForEdition? (before : ReadingTree) (changed : ChildPath) (replacement : Tree)
    (nextReading : CnLaw.LegalModel.ConceptReading) : Option ReadingTree := do
  unless sameLocation before.reading.source.provision nextReading.source.provision &&
      before.reading.source.provision.edition != nextReading.source.provision.edition do none
  let nextTree ← before.tree.replaceAt? replacement changed
  ReadingTree.bind? nextTree nextReading

structure SubtreeTransition where
  priorSource : CnLaw.LawSource.SourceText
  nextSource : CnLaw.LawSource.SourceText
  priorSpan : Nat × Nat
  nextSpan : Nat × Nat
  sameWording : Bool
  sameShape : Bool
  pathChanged : Bool
  contextChanged : Bool

/-- AI: Compare an explicit pair of corresponding fragments. Equal wording alone never
certifies unchanged meaning; reattachment and neighboring changes remain observable. -/
def ReadingTree.compareFragment? (before after : ReadingTree) (fromPath toPath : ChildPath) :
    Option SubtreeTransition := do
  let oldSource := before.reading.source
  let newSource := after.reading.source
  unless sameLocation oldSource.provision newSource.provision &&
      oldSource.provision.edition != newSource.provision.edition do none
  let a ← before.tree.locate? fromPath
  let b ← after.tree.locate? toPath
  let aText := String.join a.fragment.tokens
  let bText := String.join b.fragment.tokens
  return ⟨oldSource, newSource, (a.offset, a.offset + aText.length),
    (b.offset, b.offset + bText.length), aText == bText, a.fragment.shape == b.fragment.shape,
    fromPath != toPath, a.parents != b.parents⟩

/-- AI: Clause-level provenance alongside the fragment transition. Reviewers can see
that an identical subtree may be exposed under a different set of edition-bound readings. -/
structure ArticleFragmentTransition where
  syntaxChange : SubtreeTransition
  priorReadingIds : List String
  nextReadingIds : List String

/-- AI: Use the common authored clause key, never a textual search or list position, to
align clauses across versions. Paths within an edited clause must be supplied explicitly. -/
def Article.compareFragmentAcross? (article : Article Edition) (key : Lean.Name)
    (before after : Edition) (fromPath toPath : ChildPath) : Option ArticleFragmentTransition := do
  let [prior] := (article before).filter (·.key == key) | none
  let [next] := (article after).filter (·.key == key) | none
  let change ← prior.tree.compareFragment? next.tree fromPath toPath
  return ⟨change, prior.subreadings.map (·.2.id), next.subreadings.map (·.2.id)⟩

/-- AI: Guard each replacement by the old subtree's full shape, not just its position.
Several edits from one legal event use paths into the same preceding tree. -/
structure SubtreeEdit where
  path : ChildPath
  expected : List ShapeMark
  replacement : Tree

private def pathPrefix : ChildPath → ChildPath → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: aa, b :: bb => a == b && pathPrefix aa bb

private def disjointEdits : List SubtreeEdit → Bool
  | [] => true
  | first :: later =>
    later.all (fun edit =>
      !pathPrefix first.path edit.path && !pathPrefix edit.path first.path) &&
      disjointEdits later

/-- AI: Rebuild only branches with edits. Stale or overlapping paths fail, and the
final tree must reproduce the exact quotation of the target edition. -/
def ReadingTree.applyEdits? (before : ReadingTree) (edits : List SubtreeEdit)
    (nextReading : CnLaw.LegalModel.ConceptReading) : Option ReadingTree := do
  unless sameLocation before.reading.source.provision nextReading.source.provision &&
      before.reading.source.provision.edition != nextReading.source.provision.edition &&
      disjointEdits edits do none
  let nextTree ← edits.foldlM (fun tree edit => do
    let old ← tree.locate? edit.path
    unless old.fragment.shape == edit.expected do none
    tree.replaceAt? edit.replacement edit.path) before.tree
  ReadingTree.bind? nextTree nextReading

/-- AI: One effective event for an affected sentence, with the expected predecessor
and the new source reading. Unaffected sentences need not store a row. -/
structure SentenceAmendment (Instant : Type) where
  id : String
  authority : CnLaw.LawSource.SourceText
  effective : Instant
  predecessor : CnLaw.LawSource.SourceText
  edits : List SubtreeEdit
  result : CnLaw.LegalModel.ConceptReading

/-- AI: Replay a single sentence's effective changes in recorded order. Equal instants
preserve that explicit order; a missing predecessor is an error, not a fallback.
This internal step does not establish that the recorded history is complete. -/
private def ReadingTree.replayThrough? [LE Instant] [DecidableLE Instant]
    (initial : ReadingTree) (events : List (SentenceAmendment Instant)) (when_ : Instant) :
    Option ReadingTree := do
  let mut prior : Option Instant := none
  let mut current := initial
  for event in events do
    if let some t := prior then
      unless t ≤ event.effective do none
    prior := some event.effective
    if event.effective ≤ when_ then
      unless event.id != "" && event.authority.quotation != "" &&
          current.reading.source == event.predecessor do none
      current ← current.applyEdits? event.edits event.result
  return current

/-- AI: The bounds come from checked coverage of this sentence's amendment
history, not from the last amendment's date. The upper bound is inclusive. -/
inductive SentenceHistoryResult where
  | reconstructed (tree : ReadingTree)
  | outsideVerifiedCoverage
  | inconsistentHistory

/-- AI: Reconstruct only inside the externally verified history interval. Coverage
must be for this exact sentence and baseline; it is not inferred from a nonempty
event list. Recorded order is used only for ties within that verified history. -/
def ReadingTree.reconstructWithin [LE Instant] [DecidableLE Instant]
    (initial : ReadingTree) (events : List (SentenceAmendment Instant))
    (verifiedFrom verifiedThrough query : Instant) : SentenceHistoryResult :=
  if verifiedFrom ≤ query ∧ query ≤ verifiedThrough then
    if events.all (fun e => decide (verifiedFrom ≤ e.effective)) then
      match initial.replayThrough? events query with
      | some tree => .reconstructed tree
      | none => .inconsistentHistory
    else .inconsistentHistory
  else .outsideVerifiedCoverage

end CnLaw.Syntax
