import Lean.Data.Json
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousLegislation
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Kernel.InterpretationReview
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyProtection
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.LegislativePowers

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

local instance : Repr CnLaw.Semantics.Constitution.LocalOrgans.Level where
  reprPrec value _ := match value with
    | .belowCounty => ".belowCounty"
    | .county => ".county"
    | .aboveCounty => ".aboveCounty"

private def point [Repr α] {model : LegalModel (List α)} (r : String × Json)
    (m : LegalModel.EnumerationMapping model) (dimension : String) : String × Json :=
  let rows := m.entries.map fun (text, values) =>
    Json.mkObj [("text", toJson text), ("values", toJson (values.map reprStr))]
  (r.1, Json.mkObj [("reading", r.2), ("dimension", toJson dimension), ("mapping", toJson rows),
    ("reviewQuestion", toJson s!"同版原文与现有映射相比，{dimension}有没有扩大、缩小或遗漏？")])

private def inspect (r : String × Json) (dimension : String) : String × Json :=
  (r.1, Json.mkObj [("reading", r.2), ("dimension", toJson dimension), ("mapping", Json.arr #[]),
    ("reviewQuestion", toJson s!"同版原文是否支持模型对{dimension}的表达？")])

def main (args : List String) : IO UInt32 := do
  let [revision, mapped, total] := args | throw (IO.userError "Expected revision and coverage")
  let rows := [
    point (formalReview "committee-enumeration" ``grassrootsDutiesBinding grassrootsDutiesBinding.reading revision)
      grassrootsDutiesMapping "明列项和开放范围",
    inspect (formalReview "committee-open-scope" ``grassrootsCommitteeScopeBinding grassrootsCommitteeScopeBinding.reading revision)
      "开放列举、外部依据及待认定",
    point (formalReview "committee-duty-actor" ``grassrootsDutiesBinding grassrootsDutiesBinding.reading revision)
      grassrootsDutiesMapping "职责承担主体",
    inspect (formalReview "organization-class" ``grassrootsAutonomyClass grassrootsAutonomyClass.reading revision)
      "机构类别与实际身份的区别",
    point (formalReview "standing-scope" ``standingScopeActors standingScopeActors.reading revision)
      standingScopeActorsMapping "县级以上的层级和机构范围",
    inspect (formalReview "classification-not-inferred" ``classOfOrganBinding classOfOrganBinding.reading revision)
      "未确认类型与否定机构存在的区别",
    point (formalReview "highest-organ" ``statePowerRelations statePowerRelations.reading revision)
      statePowerRelationsMapping "最高国家权力机关与常设机关的关系",
    inspect (formalReview "military-term" ``CentralMilitaryCommission.militaryTermModelBinding
      CentralMilitaryCommission.militaryTermModelBinding.reading revision) "届期相等与具体起止日",
    point (formalReview "approval-translation" ``AutonomousLegislation.regionalProcedure
      AutonomousLegislation.regionalProcedure.reading revision)
      AutonomousLegislation.regionalProcedureMapping "自治区的批准机关、批准及生效条件",
    point (formalReview "approval-filing" ``AutonomousLegislation.lowerProcedure
      AutonomousLegislation.lowerProcedure.reading revision)
      AutonomousLegislation.lowerProcedureMapping "自治州、自治县的批准与备案及二者主体",
    inspect (formalReview "approval-requirements" ``AutonomousLegislation.approvalEffectBinding
      AutonomousLegislation.approvalEffectBinding.reading revision) "批准机关、所属地域与有效批准等条件",
    inspect (formalReview "edition-boundary" ``grassrootsCommitteeScopeBinding
      grassrootsCommitteeScopeBinding.reading revision) "该版原文及历史版的适用范围",
    inspect (formalReview "permission-polarity" ``DeputyProtection.measureProtectionBinding
      DeputyProtection.measureProtectionBinding.reading revision) "非经许可、许可主体、会期及证据未知",
    point (formalReview "vote-strict-majority" ``LegislativePowers.ordinaryMotionVote
      LegislativePowers.ordinaryMotionVote.reading revision) LegislativePowers.ordinaryMotionVoteMapping
      "过半数的比较边界与全体代表分母",
    point (formalReview "vote-inclusive-two-thirds" ``LegislativePowers.constitutionalAmendmentVote
      LegislativePowers.constitutionalAmendmentVote.reading revision) LegislativePowers.constitutionalAmendmentVoteMapping
      "三分之二以上的比较边界及表决通过与提议的区别",
    inspect (formalReview "ordinary-election-deadline" ``Congress.ordinaryElectionBinding
      Congress.ordinaryElectionBinding.reading revision) "通常选举的起算事件、两个月及截止边界",
    inspect (formalReview "emergency-election-deadline" ``Congress.emergencyElectionDeadline
      Congress.emergencyElectionDeadline.reading revision) "非常情况结束这一事件和其后一年内的时间范围"]
  IO.println (Json.mkObj [
    ("points", Json.mkObj rows),
    ("segmentationQuestion", toJson ("固定 Norm 中的列举及开放范围是否分开对照？" : String)),
    ("coverageQuestion", toJson s!"文字映射覆盖 {mapped}/{total} 个原文字符；其余部分是否需要补充映射？")
  ]).compress
  return 0
