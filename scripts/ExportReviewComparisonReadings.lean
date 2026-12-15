import Lean.Data.Json
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Kernel.InterpretationReview

/-! Read the formal readings from compiled Semantics. No author-written shadow readings. -/
open Lean CnLaw CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.LocalOrgans

private def locationJson (p : Provision) : Json :=
  Json.mkObj [
    ("instrument", match p.law with | .registered id => toJson id | .pending _ _ => Json.null),
    ("edition", toJson p.edition),
    ("article", match p.article with | .ordinary n => toJson n | _ => Json.null),
    ("paragraph", toJson p.paragraph)]

private def sourceJson (s : SourceText) : Json :=
  Json.mkObj [("provision", locationJson s.provision), ("quotation", toJson s.quotation)]

private def formalReview (id : String) (decl : Name) (r : Reading SourceText) (revision : String) :
    String × Json :=
  let target := ReviewTarget.ofReading r decl.toString revision
  (id, Json.mkObj [
    ("declaration", toJson decl.toString), ("revision", toJson target.revision),
    ("source", sourceJson r.source), ("conclusion", toJson r.conclusion),
    ("scopeNote", toJson r.scopeNote),
    ("reviewQuestion", toJson s!"按所列法源与适用范围，是否支持现有模型读法「{r.conclusion}」？"),
    ("supporting", Json.arr (r.supporting.map (fun s =>
      Json.mkObj [("source", sourceJson s.source), ("scopeNote", toJson s.scopeNote)])).toArray)])

def main (args : List String) : IO UInt32 := do
  let [revision, normStatement, mapped, total] := args |
    throw (IO.userError "Expected source revision, Norm statement and checked coverage counts")
  let rows := [
    formalReview "committee-enumeration" ``grassrootsDutiesBinding grassrootsDutiesBinding.reading revision,
    formalReview "committee-open-scope" ``grassrootsCommitteeScopeBinding grassrootsCommitteeScopeBinding.reading revision,
    formalReview "committee-duty-actor" ``grassrootsDutiesBinding grassrootsDutiesBinding.reading revision,
    formalReview "organization-class" ``grassrootsAutonomyClass grassrootsAutonomyClass.reading revision,
    formalReview "standing-scope" ``standingScopeActors standingScopeActors.reading revision,
    formalReview "classification-not-inferred" ``classOfOrganBinding classOfOrganBinding.reading revision,
    formalReview "highest-organ" ``statePowerStatusModelBinding statePowerStatusModelBinding.reading revision,
    formalReview "military-term" ``CentralMilitaryCommission.militaryTermModelBinding
      CentralMilitaryCommission.militaryTermModelBinding.reading revision,
    formalReview "approval-translation" ``AutonomousLegislation.regionalProcedure
      AutonomousLegislation.regionalProcedure.reading revision,
    formalReview "edition-boundary" ``grassrootsCommitteeScopeBinding grassrootsCommitteeScopeBinding.reading revision]
  let projection := grassrootsDutiesProjection
  let compareStatement (statement : String) : Option Bool :=
    (projection.decode statement).map (fun values => decide (values.Perm grassrootsDutiesBinding.expected))
  if compareStatement normStatement != some true then
    throw (IO.userError "The actual Norm statement does not match the compiled model")
  let statementRows := projection.variants.filterMap (fun (mutate, expected) =>
    if expected == some false then
      let revised := mutate normStatement
      some <| Json.mkObj [
        ("replacement", toJson revised),
        ("disagrees", toJson (compareStatement revised == some false)),
        ("question", toJson s!"只修改 Norm 如下，能否仍与同一模型相符？\n{normStatement}\n→ {revised}")]
    else none)
  let actorRows := projection.wrongActors.map fun actor =>
    Json.mkObj [
      ("replacement", toJson actor),
      ("disagrees", toJson (actor != projection.actor)),
      ("question", toJson s!"原主体「{projection.actor}」能否换成「{actor}」？")]
  let projectionData := Json.mkObj [
    ("actor", toJson projection.actor),
    ("scopeNoExternalBasis", toJson (reprStr (grassrootsCommitteeScope localGovernmentType none))),
    ("negativeStatementVariants", toJson statementRows),
    ("negativeActorVariants", toJson actorRows),
    ("segmentationQuestion", toJson ("固定 Norm 中的列举及开放范围是否分开对照？" : String)),
    ("coverageQuestion", toJson s!"文字映射覆盖 {mapped}/{total} 个原文字符；未覆盖字符是否需要补充映射？")]
  IO.println (Json.mkObj [("readings", Json.mkObj rows), ("projection", projectionData)]).compress
  return 0
