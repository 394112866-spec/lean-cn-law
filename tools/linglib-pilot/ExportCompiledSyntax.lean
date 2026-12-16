import CnLaw.Syntax.Article

/-! AI: Transport an existing compiled projection, with no handwritten token list or edges.
The Linglib-only consumer reads the resulting data, not this project's dependencies. -/
namespace LinglibPilot
open Lean CnLaw.Syntax CnLaw.LawSource

structure WireNode where
  parent : Option Nat
  word : Option String
  deriving ToJson

mutual
  private def encodeTree (tree : Tree) (parent : Option Nat) (nodes : Array WireNode) :
      Array WireNode :=
    match tree with
    | .word text _ => nodes.push ⟨parent, some text⟩
    | .phrase _ first rest _ =>
      let here := some nodes.size
      encodeChildren rest here (encodeTree first here (nodes.push ⟨parent, none⟩))
  private def encodeChildren (trees : List Tree) (parent : Option Nat) (nodes : Array WireNode) :
      Array WireNode :=
    match trees with
    | [] => nodes
    | first :: rest => encodeChildren rest parent (encodeTree first parent nodes)
end

private def encodeSentence (row : SentenceProjection) : Json :=
  let p := row.source.provision
  let law := match p.law with
    | .registered id => id
    | .pending key _ => key
  Json.mkObj [("law", toJson law), ("edition", toJson p.edition), ("article", toJson p.article.key),
    ("paragraph", toJson p.paragraph), ("key", toJson row.key.toString),
    ("quotation", toJson row.source.quotation), ("nodes", toJson (encodeTree row.tree none #[]))]

def dumpCompiledSyntax (projection : ArticleProjection) : IO Unit :=
  IO.println (Json.arr (projection.sentences.toArray.map encodeSentence)).compress

end LinglibPilot
