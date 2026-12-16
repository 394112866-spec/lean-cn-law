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
    | .phrase kind first rest => .enter kind :: (first.shape ++ Tree.shapeList rest ++ [.leave])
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
    let .phrase role first rest := tree | none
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
    let .phrase role first rest := tree | none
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

end CnLaw.Syntax
