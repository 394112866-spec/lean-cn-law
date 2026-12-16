import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-! Regression examples for article 1 through its public modeling interfaces. -/

namespace CnLaw.Semantics.Constitution.StateInstitutions

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Shared.StateOrganizations (PRC)
open CnLaw.Semantics.Shared.PoliticalOrganizations (CPC cpcOrgId)
open CnLaw.Semantics.Shared.Qualifiers (QualifierKind DegreeAdverbKind TemporalQualifier TemporalDegreeAdverb DegreeQualification)
open CnLaw.LegalModel
open CnLaw.Objects (PersonId TemporalPersonCollection PropertyAttribution PropertyCoordination)
open CnLaw.Semantics.Shared.LegalIdentityRelations (TemporalPersonStatus unionPersonRangesAt)
open CnLaw.Semantics.Shared.ActionVocabulary (Action TemporalAction)
open CnLaw.Semantics.Shared.PoliticalConcepts
open CnLaw.TemporalValidity (Day ProvisionWindow)
open CnLaw.Semantics.Shared.LegalIdentityRelations
open CnLaw.Interpretation (Candidate)

example : article1StateCategoryAt CnLaw.TemporalValidity.dateClock PRC 19821203 = .undetermined ∧
    article1StateCategoryAt CnLaw.TemporalValidity.dateClock PRC 19821204 = .established ∧
    article1StateCategoryAt CnLaw.TemporalValidity.dateClock PRC 20180311 = .established := by decide

example : (article1StateNatureAtInstant (⟨Prod.fst⟩ :
    CnLaw.TemporalValidity.EditionClock (Day × Nat)) (19821203, 23)).isNone = true := by decide

example : (article1StateNatureAtInstant (⟨Prod.fst⟩ :
    CnLaw.TemporalValidity.EditionClock (Day × Nat)) (19821204, 0)).isSome = true := by decide

example (context : Article1StateNatureContext) (a b : ConceptReading) (day : Day)
    (recorded : stateNatureOn day)
    (readings : context.concepts.meaningsAt prcIdeology.value day = [a,b])
    (first : context.followsMeaning day PRC.id a) (second : context.followsMeaning day PRC.id b) :
    stateNatureUnder context a day ∧ stateNatureUnder context b day :=
  ⟨⟨recorded, by simp [readings], first⟩, ⟨recorded, by simp [readings], second⟩⟩

example : prcOrgId = (⟨"cn-prc"⟩ : OrgId) := rfl

example : hasRecordedStateNature PRC 20180311 := by unfold hasRecordedStateNature; decide

example : hasRecordedStateNature PRC 19821204 := by unfold hasRecordedStateNature; decide

example : ¬ hasRecordedStateNature PRC 19821203 := by unfold hasRecordedStateNature; decide

example : stateNaturePropertyAt PRC prcIdeology 19821204 = some .socialism := by decide

example : stateNaturePropertyAt PRC prcIdeology 19821203 = none := by decide

example : constitutionalStateNature.expected.length = 5 ∧
    .stateNatureProperty (.organizationCategory stateOrgType) ∈ constitutionalStateNature.expected := by decide

example : decodeStateNatureStatement
    "是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义" = none := by decide

example : workerPeasantFoundation.subject = PRC.id ∧
    workerPeasantFoundation.basis.id = workerPeasantAlliance.id := by decide

example : workerPeasantFoundation.basis.id ≠ workerClass.id := by decide

example : workerClass.id.kind ≠ workerPeasantAlliance.id.kind := by decide

example (day : Day) : workerClass.membersAt (fun _ _ => true) day = none := rfl

example (day : Day) : workerPeasantAlliance.membersAt (fun _ _ => true) day = none := rfl

-- 身份证据只影响身份查询，不能凭此填充阶级成员记录。
example (source : CnLaw.LawSource.SourceText) (day : Day) :
    workerStatus.statusAt [⟨⟨"example"⟩, .worker, true, ⟨fun _ => true⟩, .recorded source⟩]
      (fun _ _ => false) ⟨"example"⟩ day = .established ∧
    workerClass.membersAt (fun _ _ => true) day = none := ⟨rfl, rfl⟩

example (day : Day) :
    workerStatus.statusAt [] (fun _ _ => true) ⟨"example"⟩ day = .undetermined := rfl

example : decodeStateNatureStatement
    "是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家" =
      some constitutionalStateNature.expected := by decide

example : decodeStateNatureStatement
    "是工人阶级领导的、以工农联盟为基础的社会主义国家" = none := by decide

example : decodeStateNatureStatement
    "是工农联盟领导的、以工人阶级为基础的人民民主专政的社会主义国家" = none := by decide

-- 另一条有效解释不阻止逐一采用明确选择的候选。
example (facts : Article1SystemFacts) (day : Day) (chosen : FundamentalSystemReadingChoice)
    (other : ConceptReading)
    (two : facts.meaningsAt .socialismWithChineseCharacteristics day = [other, chosen.reading])
    (criterion : chosen.classification ∈ facts.classifications .socialismWithChineseCharacteristics chosen.reading)
    (active : sourceInForce facts.validity day chosen.classification.criterion.reading.source = true) :
    facts.selectedSystemsAt .socialismWithChineseCharacteristics (fun _ => some chosen) day
      (fundamentalComparisonSet facts.systems chosen.reading chosen.classification) :=
  ⟨chosen, rfl, by simp [two], criterion, active, rfl⟩

example (inputs : FundamentalSystemStatementInputs) (day : Day)
    (missing : inputs.choiceAt day = none) : ¬ fundamentalSystemAt inputs day := by
  simp [fundamentalSystemAt, FundamentalSystemStatementInputs.socialistSystemSetAt, Article1SystemFacts.selectedSystemsAt, missing]

example (inputs : FundamentalSystemStatementInputs) (day : Day)
    (missing : inputs.facts.fundamentalSetOn day = none) : ¬ fundamentalSystemAt inputs day := by
  simp [fundamentalSystemAt, FundamentalSystemStatementInputs.socialistSystemSetAt, Article1SystemFacts.selectedSystemsAt, missing]

example (inputs : FundamentalSystemStatementInputs) (day : Day) (members : PoliticalSystemSet)
    (selected : inputs.selectsDatedChineseSystemAt day members) : ∃ id, members id := by
  obtain ⟨_, system, _, _, _, _, _, _, _, rfl⟩ := selected
  exact ⟨system, rfl⟩

example (inputs : FundamentalSystemStatementInputs) (day : Day)
    (system : PoliticalSystemId) (socialist chinese : PoliticalSystemSet)
    (identity : inputs.facts.systemForRoleAt .inUse day = some system)
    (selected : inputs.socialistSystemSetAt day socialist)
    (cc : inputs.facts.selectedSystemsAt .socialismWithChineseCharacteristics inputs.chineseChoiceAt day chinese)
    (sourceInForce : protectionReadingContext.activeOn day = true)
    (inSocialist : socialist system) (inChinese : chinese system) :
    inputs.selectsDatedChineseSystemAt day (fun candidate => candidate = system) :=
  ⟨sourceInForce, system, socialist, chinese, identity, selected, cc, inSocialist, inChinese, rfl⟩

example (inputs : FundamentalSystemStatementInputs) (members : PoliticalSystemSet) :
    ¬ inputs.selectsDatedChineseSystemAt 20180310 members := by
  intro selected
  exact (by decide : protectionReadingContext.activeOn 20180310 ≠ true) selected.1

example : protectionReadingContext.activeOn 20180311 = true := by decide

example (inputs : FundamentalSystemStatementInputs) (day : Day) (members : PoliticalSystemSet)
    (missing : inputs.facts.systemForRoleAt .inUse day = none) :
    ¬ inputs.selectsDatedChineseSystemAt day members := by
  simp [FundamentalSystemStatementInputs.selectsDatedChineseSystemAt, missing]

-- 只要给出同一个当日解释选择，款首和款末的一般读法就没有第二套制度范围。
example (inputs : FundamentalSystemStatementInputs) (day : Day) :
    fundamentalSystemAt inputs day ↔
      article1RetainedWindow.statusAt day = .inForce ∧
      ∃ socialist fundamental : PoliticalSystemSet,
        Article1ProtectionTarget.socialistClass.selectsSystemsAt inputs day socialist ∧
        inputs.facts.fundamentalSetOn day = some fundamental ∧ socialist = fundamental :=
  Iff.rfl

example : workerLeadershipAction.id = partyLeadershipAction.id := rfl

example : CPC.id = cpcOrgId ∧ CPC.id ≠ PRC.id := ⟨rfl, by decide⟩

example (instant : Instant) :
    CPC.categoryStatusAt [] (fun _ _ => true) stateOrgType instant = .undetermined := rfl

example : prcSystemProhibitionRule.normState = PRC.id := rfl

example : prcSystemProhibitionRule.action = systemUnderminingAction.id := rfl

example : (systemUnderminingAction.meaningAt (fun _ => none) 20180311).isEmpty = true := rfl

example : constitutionalArticle1Paragraph2.quotation =
    fundamentalSystemStatement.quotation ++ partyLeadershipStatement.quotation ++
      fundamentalSystemProhibition.quotation := rfl

example (inputs : Article1ProhibitionInputs) (day : Day) (actor : SystemProhibitionActor)
    (action : Action) (system : PoliticalSystemId) (outside : article1RetainedWindow.statusAt day ≠ .inForce) :
    ¬ (inputs.appliesTo day actor action system).established := fun h => outside h.1.1

example (inputs : Article1ProhibitionInputs) (day : Day) (actor : SystemProhibitionActor)
    (action : Action) (system : PoliticalSystemId)
    (missing : ∀ members, ¬ inputs.reading.selectsSystemsAt inputs.interpretation day members) :
    ¬ (inputs.appliesTo day actor action system).established := by
  rintro ⟨⟨_, _, members, selected, _⟩, _⟩
  exact missing members selected

example (e : Article1ActorEvidence) (day : Day) (actor : SystemProhibitionActor) :
    (Article1ActorScope.mk false false).evidenceAt e day actor = .established := by
  cases actor <;> rfl

example (scope : Article1ActorScope) (e : Article1ActorEvidence) (day : Day) (person : PersonId)
    (missing : scope.evidenceAt e day (.inr person) = .undetermined) :
    scope.conditionAt e day (.inr person) = .requires (.nationality person PRC.id) := by
  simp [Article1ActorScope.conditionAt, missing]

example (scope : Article1ActorScope) (e : Article1ActorEvidence) (day : Day) (org : OrgId)
    (missing : scope.evidenceAt e day (.inl org) = .undetermined) :
    scope.conditionAt e day (.inl org) = .requires (.organizationRegistration org PRC.id) := by
  simp [Article1ActorScope.conditionAt, missing]

example (scope : Article1ActorScope) (e : Article1ActorEvidence) (day : Day)
    (actor : SystemProhibitionActor) (opposite : scope.evidenceAt e day actor = .negated) :
    ¬ (scope.conditionAt e day actor).establishedP := by
  simp [Article1ActorScope.conditionAt, opposite, ScopeCondition.establishedP]

example (scope : Article1ActorScope) (registration : OrganizationRegistration) (nationality : Nationality)
    (org : OrgId) (restricted : scope.requireChinaRegistration = true) :
    scope.eligible registration nationality (.inl org) ↔ registration org prcOrgId := by
  simp [Article1ActorScope.eligible, restricted]

example (scope : Article1ActorScope) (registration : OrganizationRegistration) (nationality : Nationality)
    (person : CnLaw.Objects.PersonId) (restricted : scope.requireChineseNationality = true) :
    scope.eligible registration nationality (.inr person) ↔ nationality person prcOrgId := by
  simp [Article1ActorScope.eligible, restricted]

example : article1Paragraph2Validity.expected = edition2018.validityWindow := rfl

example : article1Paragraph2Window.statusAt 20180310 = .notYetInForce := by decide

example : article1Paragraph2Window.statusAt 20180311 = .inForce := by decide

example (facts : Article1SystemFacts) (day : Day) (system : PoliticalSystemId)
    (missing : facts.systemForRoleAt .inUse day = none) :
    ¬ facts.chineseSystemAt day system := by
  simp [Article1SystemFacts.chineseSystemAt, Article1SystemFacts.chineseSystemSetAt, missing]

example (facts : Article1SystemFacts) (day : Day)
    (unknown : facts.meaningsAt .socialism day = []) :
    facts.uniqueSystemsAt .socialism day = none := by
  simp [Article1SystemFacts.uniqueSystemsAt, unknown]

example (facts : Article1SystemFacts) (day : Day) (left right : ConceptReading)
    (competing : facts.meaningsAt .socialism day = [left, right]) :
    facts.uniqueSystemsAt .socialism day = none := by
  simp [Article1SystemFacts.uniqueSystemsAt, competing]

example (facts : Article1SystemFacts) (day : Day) (reading : ConceptReading)
    (one : facts.meaningsAt .socialism day = [reading])
    (missing : facts.classifications .socialism reading = []) :
    facts.uniqueSystemsAt .socialism day = none := by
  simp [Article1SystemFacts.uniqueSystemsAt, Article1SystemFacts.systemsForReadingAt, one, missing]

example (inputs : FundamentalSystemStatementInputs) (day : Day) (reading : Article1ProtectionTarget)
    (missing : ∀ members, ¬ reading.selectsSystemsAt inputs day members)
    (eligible : Day → SystemProhibitionActor → Prop)
    (prohibited : Day → SystemProhibitionActor → Action → PoliticalSystemId → Prop) :
    ¬ article1ProhibitionOn inputs reading eligible prohibited day := by
  rintro ⟨_, members, selected, _⟩
  exact missing members selected

-- 即使两种解释同时有效，每次明确选定一种，款首与款末仍得到同一个集合。
example (first second : FundamentalSystemStatementInputs) (day : Day)
    (left right : PoliticalSystemSet)
    (firstSelected : first.socialistSystemSetAt day left)
    (secondSelected : second.socialistSystemSetAt day right) :
    Article1ProtectionTarget.socialistClass.selectsSystemsAt first day left ∧
    Article1ProtectionTarget.socialistClass.selectsSystemsAt second day right :=
  ⟨firstSelected, secondSelected⟩

example (facts : Article1SystemFacts) (id : IdeologyId) :
    (facts.ideologyObject id).id = (facts.ideology id).id ∧
    (facts.ideologyObject id).readings = (facts.ideology id).readings := ⟨rfl, rfl⟩

example (facts : Article1SystemFacts) :
    (facts.ideologyObject .socialismWithChineseCharacteristics).attributes = [partyLeadershipFeature] := rfl

example (facts : Article1SystemFacts) :
    (facts.ideologyObject .socialism).attributes = [] := rfl

example : partyLeadershipFeature.subject = .socialismWithChineseCharacteristics := rfl

example : partyLeadershipFeature.key = (.superlative, .essential) := rfl

example : essentialFeatureQualification.degree.id = .superlative := rfl

example : essentialFeatureQualification.qualifier.id = .essential := rfl

-- 三个词的解释都不能从缺省的法源效力推断。
example : foundationQualifier.meaningAt (fun _ => none) 20180311 = [] := rfl

example : fundamentalQualifier.meaningAt (fun _ => none) 20180311 = [] := rfl

example : essentialQualifier.meaningAt (fun _ => none) 20180311 = [] := rfl

example : superlativeAdverb.meaningAt (fun _ => none) 20180311 = [] := rfl

example :
    (essentialQualifier.meaningAt (fun _ => some edition2018.validityWindow) 20180311).length = 1 := by decide

example : socialistFundamentalSystemProjection.decode "是中华人民共和国的制度" = none := by decide

example : partyLeadershipPrincipleProjection.decode "是中国特色社会主义的特征" = none := by decide

example : fundamentalSystemSubjectsProjection.decode "任何组织" = none := by decide

end CnLaw.Semantics.Constitution.StateInstitutions
