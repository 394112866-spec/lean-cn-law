import Linglib.Syntax.DependencyGrammar.Basic

/-! AI: Optional verification of a supplied dependency analysis. No legal readings are selected here. -/
namespace LinglibPilot
open DependencyGrammar

def treeMatches {n : Nat} {Relation : Type} [DecidableEq Relation]
    (text : String) (tokens : Fin n → String) (root : Fin n)
    (arcs : List (Fin n × Fin n × Relation)) : Bool :=
  let graph := DependencyGraph.ofArcs arcs
  let positions := List.finRange n
  let heads := fun dep => positions.filter fun head => (graph.label head dep).isSome
  let reachesRoot := fun (start : Fin n) =>
    (List.range n).foldl (fun current _ => ((heads current).head?).getD current) start == root
  String.join (positions.map tokens) == text &&
    arcs.length == n - 1 &&
    positions.all (fun pos => !(tokens pos).isEmpty) &&
    positions.all (fun pos => (heads pos).length == if pos == root then 0 else 1) &&
    positions.all reachesRoot

end LinglibPilot
