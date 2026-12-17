import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-! AI: Source-node discovery and occurrence-bound interpretation models. -/
namespace CnLaw.TerminologyCatalogueChecks
open CnLaw.Syntax
open CnLaw.LegalModel

private def source : ConceptReading :=
  { source := ⟨⟨.registered "fixture", "review", .ordinary 1, "1"⟩, "甲"⟩
    methods := [.literal], conclusion := "解释", scopeNote := "测试适用地" }

private def shared : Terminology.TermId := ⟨`fixtureTerm⟩
private def other : Terminology.TermId := ⟨`otherTerm⟩

private def accepted : Terminology.Candidate Nat := ⟨shared, `accepted, fun _ => 1⟩
private def omitted : Terminology.Candidate Nat := ⟨shared, `omitted, fun _ => 2⟩
private def localModel : Terminology.Candidate Nat := ⟨shared, `localModel, fun _ => 3⟩
private def otherModel : Terminology.Candidate Nat := ⟨other, `otherModel, fun _ => 4⟩

example : (Terminology.select shared source [accepted, localModel]).map (·.map (·.1)) =
    some [`accepted, `localModel] := by decide

example : (Terminology.select shared source [accepted, accepted]).isNone = true := by decide
example : (Terminology.select shared source [accepted, otherModel]).isNone = true := by decide

example : Terminology.querySelectedAt shared source [accepted, localModel]
    (fun _ (_ : Nat) => true) (fun _ _ _ => true) (fun n _ => if n == 1 then some true else none) 0 =
    some [(`accepted, some true), (`localModel, none)] := by decide

example : Terminology.querySelectedAt shared source [omitted]
    (fun _ (_ : Nat) => false) (fun _ _ _ => true) (fun n _ => some n) 0 = none := by decide

-- AI: Discover two distinct answers at the same facts and instant, without a separate model.
private def fixtureQuery : Terminology.QueryContext Nat Nat Nat Bool :=
  ⟨source, (fun _ _ facts => facts > 0), (fun candidate _ atTime _ => candidate.key != `localModel || atTime >= 20180311), fun threshold _ facts => some (decide (threshold ≤ facts))⟩

example : fixtureQuery.candidateApplies localModel source 20040314 2 = false := by decide

private def differingCase := fixtureQuery.distinguish accepted localModel 20180311 2 (by
  refine ⟨rfl, by decide, rfl, ?_⟩
  change true ≠ false
  decide)

private def differingFromOmitted := fixtureQuery.distinguish omitted localModel 20180311 2 (by
  refine ⟨rfl, by decide, rfl, ?_⟩
  change true ≠ false
  decide)

example : (Terminology.Offer.withDifferences "新模型" "门槛从一或二变为三"
    differingCase [differingFromOmitted]).comparedWith = [`accepted, `omitted] := rfl

private def phenomenon : ClauseTree Unit :=
  register_term_models shared models
    [Terminology.Offer.withDifferences "新模型" "门槛从一或二变为三"
      differingCase [differingFromOmitted]] =>
    .word { text := "甲", category := "term", explanation := "测试原文", value := () }

#guard ((phenomenon.termEntries source.source 0).2.flatMap
  (fun entry => entry.models.flatMap (fun offer => offer.evidence.map (·.baseline)))) ==
  [`accepted, `omitted]

#guard ((Terminology.lookup terminology_index "工农联盟").map fun (term, options) =>
  (term.tokenCount, options.length)) == [(3, 1)]

#guard ((Terminology.lookup terminology_index "社会主义").map fun (term, options) =>
  (term.tokenCount, options.length)) == [(1, 1)]

-- AI: Both readings have a determined set at the same instant; a different
-- known socialist system is included by the general reading but not by the singleton.
open CnLaw.Semantics.Constitution.StateInstitutions CnLaw.Semantics.Shared.PoliticalConcepts in
example (f : Article1ProtectionTargetCase Int)
    (actual : PoliticalSystemId)
    (general restricted : PoliticalSystemSet)
    (_generalKnown : Article1ProtectionTarget.socialistClass.setsAtInstant
      f.clock f.classification f.knownMembersAt f.choice f.chineseChoice f.systemFacts f.instant general)
    (restrictedKnown : Article1ProtectionTarget.chineseSystemAtDate.setsAtInstant
      f.clock f.classification f.knownMembersAt f.choice f.chineseChoice f.systemFacts f.instant restricted)
    (currentKnown : Facts.uniqueVerifiedValueAt f.systemFacts f.classification.sourceValid
      fundamentalSystemStatement.expected.owner.id .inUse f.instant = some actual)
    (included : general f.target) (distinctSystem : f.target ≠ actual) :
    general f.target ∧ ¬ restricted f.target := by
  refine ⟨included, ?_⟩
  rintro member
  obtain ⟨_, system, _, _, current, _, _, _, _, rfl⟩ := restrictedKnown
  have same : system = actual := Option.some.inj (current.symm.trans currentKnown)
  exact distinctSystem (member.trans same)

-- AI: An explicit negative is required; missing data cannot witness a difference.
open CnLaw.Organization CnLaw.Objects CnLaw.Semantics.Shared.LegalIdentityRelations in
example :
    let org : OrgId := ⟨"synthetic-organisation"⟩
    let person : PersonId := ⟨"synthetic-person"⟩
    let jurisdiction : OrgId := ⟨"synthetic-jurisdiction"⟩
    let basis := PropertyBasis.recorded source.source
    let records : IdentityHistory Bool CnLaw.LawSource.SourceText :=
      ⟨[⟨person, jurisdiction, false, ⟨id⟩, basis⟩],
       [⟨org, jurisdiction, false, ⟨id⟩, basis⟩]⟩
    let classify := fun (scope : ActorIdentityScope) instant actor =>
      scope.conditionAtInstant records (fun _ _ => false) instant actor
    classify {} true (.inl org) = .established ∧
      classify { registrationIn := some jurisdiction } true (.inl org) = .excluded ∧
      classify {} true (.inr person) = .established ∧
      classify { nationalityOf := some jurisdiction } true (.inr person) = .excluded ∧
      classify { nationalityOf := some jurisdiction } false (.inr person) =
        .requires (.nationality person jurisdiction) := ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.TerminologyCatalogueChecks
