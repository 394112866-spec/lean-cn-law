import CnLaw.Syntax.Temporal
import CnLaw.Kernel.LegalModel.Attributes

/-! AI: A clause layout consumes its ordered review components; it never reparses or copies the quotation. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

inductive Layout where
  | token (slot : Option Lean.Name := none)
  | anchored (expected : Anchor)
  | span (count : Nat)
  | phrase (kind : PhraseKind) (children : List Layout)
  deriving Inhabited

mutual
  def Layout.fill (layout : Layout) (tokens : List String) : Option (List Tree × List String) :=
    match layout, tokens with
    | .token slot, text :: rest => some ([.word text slot], rest)
    | .token _, [] => none
    | .anchored expected, text :: rest => some ([.word text (some expected.slot)], rest)
    | .anchored _, [] => none
    | .span count, xs =>
      if count ≤ xs.length then some ((xs.take count).map (fun text => .word text), xs.drop count)
      else none
    | .phrase kind children, xs => do
      let (trees, tail) ← Layout.fillList children xs
      let first :: rest := trees | none
      return ([.phrase kind first rest], tail)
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
    | .phrase _ children => Layout.requiredAnchorsList children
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

/-- AI: A typed subreading retained from a named candidate, not a synthetic parser interpretation. -/
structure ArticleSubreading where
  id : String
  Value : Type
  model : LegalModel Value

def ArticleSubreading.ofCandidate (model : LegalModel (CnLaw.Interpretation.Candidate Case)) :
    ArticleSubreading := ⟨model.expected.id, _, model⟩

/-- AI: This is a single typed model, its edition-specific review components and a checked tree. -/
structure ArticleSentence where
  key : Lean.Name
  Value : Type
  model : LegalModel Value
  reviewTokens : List String
  subreadings : List (Nat × ArticleSubreading)
  tree : ReadingTree

abbrev Article (Edition : Type) := Edition → List ArticleSentence

/-- AI: Select using the same Versioned model and the same adapter as the generated frontend bindings. -/
def ArticleSentence.atEdition? {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) {base : LegalModel Value} (versions : Versioned Edition Value)
    (mapping : OrderedSourceMapping base Component) (layout : Layout)
    (adapt : List (SourceComponent Component) → CnLaw.LawSource.SourceText → List (SourceComponent Component))
    (edition : Edition)
    (interpretations : Component → List ArticleSubreading := fun _ => []) : Option ArticleSentence :=
  match versions.ruleAt? edition with
  | none => none
  | some model =>
    let components := adapt mapping.components model.reading.source
    match layout.tree? (components.map SourceComponent.text) with
    | none => none
    | some tree =>
      match ReadingTree.bind? tree model.reading with
      | none => none
      | some bound =>
        let selected := components.zipIdx.flatMap fun (component, i) =>
          (interpretations component.value).map fun sub => (i, sub)
        some ⟨key, Value, model, components.map SourceComponent.text, selected, bound⟩

/-- AI: Resolve the retained edition before constructing its sentence views. Only the
source-window operation uses day precision; the authored reading filter receives the full instant. -/
def Article.atInstant [DecidableEq Edition] (article : Article Edition)
    (family : CnLaw.Edition.Family Edition) (evidence : List (CnLaw.Edition.WindowEvidence Edition))
    (editions : List Edition) (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (readingAt : ConceptReading → Instant → Bool) (instant : Instant) : List ArticleSentence :=
  let active := editions.filter fun edition =>
    match family.reference? edition with
    | none => false
    | some ref =>
      match family.windowFor? evidence ref with
      | none => false
      | some window => window.validInterval &&
        decide (window.statusAtInstant clock instant = .inForce)
  match active with
  | [edition] => (article edition).filterMap fun clause =>
      let applies := fun reading =>
        sourceInForce (editionWindowFor? family evidence) (clock.legalDay instant) reading.source &&
          readingAt reading instant
      if applies clause.model.reading then
        some { clause with subreadings := clause.subreadings.filter (fun sub => applies sub.2.model.reading) }
      else none
  | _ => []

end CnLaw.Syntax

namespace CnLaw.Syntax
open Lean

declare_syntax_cat articleSentenceSpec
syntax "syntax_clause " term (" subreadings_by " ident)? " => " command : articleSentenceSpec
syntax "syntax_setup " command : articleSentenceSpec
syntax "reviewed_article " ident " where " articleSentenceSpec+ : command

/-- AI: Keep published clause names while assembling one authored article. Generated ordered
mappings and the grouped query share the same history, components, and version adapter. -/
macro_rules
  | `(reviewed_article $name:ident where $items:articleSentenceSpec*) => do
    let mut commands : Array (TSyntax `command) := #[]
    let mut views : Array (TSyntax `term) := #[]
    for item in items do
      match item with
      | `(articleSentenceSpec| syntax_setup $cmd:command) =>
        commands := commands.push cmd
      | `(articleSentenceSpec| syntax_clause $layout:term $[subreadings_by $extract:ident]? => $cmd:command) =>
        commands := commands.push cmd
        let extract ← match extract with
          | some fn => `($fn)
          | none => `(fun _ => [])
        match cmd with
        | `(reviewed_clause $mapping:ident : $_component:term of $_base:term at .retained
            $_editions:term in $_family:ident as $history:ident aliases_by_edition $_names:term
            $[with_review_adapter $adapter:ident]? := $_fields:term) =>
          let adapt ← match adapter with
            | some fn => `($fn)
            | none => `(fun components _ => components)
          let key := quote mapping.getId
          views := views.push (← `(fun edition =>
            ArticleSentence.atEdition? $key $history $mapping $layout $adapt edition $extract))
        | `(reviewed_clause $mapping:ident : $_component:term of_temporal $_base:ident at .retained
            $_editions:term in $_family:ident as $history:ident aliases_by_edition $_names:term
            syntax_subject $_subject:term := fun $_sentence:ident => $_fields:term) =>
          let key := quote mapping.getId
          views := views.push (← `(fun edition =>
            ArticleSentence.atEdition? $key $history $mapping $layout (fun components _ => components) edition $extract))
        | _ => Macro.throwErrorAt cmd "expected reviewed_clause"
      | _ => Macro.throwErrorAt item "expected article sentence or scoped setup"
    let grouped ← `(@[legal_auxiliary "同一个条文的各版句法、类型化模型和定序复核字段"]
      def $name := fun edition =>
        ([$views,*]).filterMap fun clause => clause edition)
    commands := commands.push grouped
    return mkNullNode commands

end CnLaw.Syntax
