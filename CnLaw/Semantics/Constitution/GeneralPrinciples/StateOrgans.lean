import CnLaw.Kernel.LegalModel.EditionBindings
import CnLaw.Kernel.LegalModel.StructuredProjection
import CnLaw.Kernel.LegalModel.TemporalQuery
import CnLaw.Kernel.TemporalPersonCollection
import CnLaw.Syntax.Projection
import CnLaw.Syntax.Continuity
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Shared.PoliticalConcepts
import CnLaw.Semantics.Shared.PoliticalOrganizations
import CnLaw.Semantics.Shared.LegalIdentityRelations
import CnLaw.Semantics.Shared.StateOrganizations
import CnLaw.Semantics.Shared.Qualifiers
import CnLaw.Semantics.Shared.ReviewVocabulary

/-!
# 宪法序言、第1—3、29条：政治组织、国家机关的一般分类与武装力量

政治组织的身份不等于国家机关或具体国家职权。序言的原文见证按2018固定正文的
无编号序言段定位；全国结构化抽取尚未覆盖这些段，不冒充 Norm 对照通过。
第2、3条的一般组织和监督关系复用各机关定义，个案产生、负责或监督事实另查。
-/

namespace CnLaw.Semantics.Constitution.StateInstitutions
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Shared.StateOrganizations (PRC)
open CnLaw.Semantics.Shared.PoliticalOrganizations (CPC cpcOrgId)
open CnLaw.Semantics.Shared.Qualifiers (QualifierKind DegreeAdverbKind TemporalQualifier TemporalDegreeAdverb DegreeQualification)

/-! ## 第1条第2款：中国共产党的指称 -/

@[legal_auxiliary "兼容既有引用；复用中国共产党的共享身份"]
abbrev communistPartyId := cpcOrgId

/-! ## 序言第10、6段：具名统一战线组织和历史叙述中的人民解放军 -/

/-- 序言中的具名组织身份；历史或政治性叙述不形式化为个别强制权限。 -/
@[legal_model] def politicalConsultativeConferenceId : OrgId := ⟨"cn-cppcc"⟩

@[legal_model] def politicalConsultativeConferenceIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 ArticleId.body "10" "社会主义的建设事业必须依靠工人、农民和知识分子，团结一切可以团结的力量。在长期的革命、建设、改革过程中，已经结成由中国共产党领导的，有各民主党派和各人民团体参加的，包括全体社会主义劳动者、社会主义事业的建设者、拥护社会主义的爱国者、拥护祖国统一和致力于中华民族伟大复兴的爱国者的广泛的爱国统一战线，这个统一战线将继续巩固和发展。中国人民政治协商会议是有广泛代表性的统一战线组织，过去发挥了重要的历史作用，今后在国家政治生活、社会生活和对外友好活动中，在进行社会主义现代化建设、维护国家的统一和团结的斗争中，将进一步发挥它的重要作用。中国共产党领导的多党合作和政治协商制度将长期存在和发展。"
     methods := [.literal]
     conclusion := "序言明文指称中国人民政治协商会议。"
     scopeNote := "2018年固定正文序言的相应段；全国Norm暂无此定位，不据历史叙述认定个案权限。" }, politicalConsultativeConferenceId⟩

@[legal_model, legal_organization] def politicalConsultativeConferenceNames : IdentityNames politicalConsultativeConferenceIdentity :=
  ⟨["中国人民政治协商会议"], by decide, by decide, by decide, false, []⟩

/-- 序言中的具名组织身份；历史或政治性叙述不形式化为个别强制权限。 -/
@[legal_model] def peoplesLiberationArmyId : OrgId := ⟨"cn-pla"⟩

@[legal_model] def peoplesLiberationArmyIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 ArticleId.body "6" "中华人民共和国成立以后，我国社会逐步实现了由新民主主义到社会主义的过渡。生产资料私有制的社会主义改造已经完成，人剥削人的制度已经消灭，社会主义制度已经确立。工人阶级领导的、以工农联盟为基础的人民民主专政，实质上即无产阶级专政，得到巩固和发展。中国人民和中国人民解放军战胜了帝国主义、霸权主义的侵略、破坏和武装挑衅，维护了国家的独立和安全，增强了国防。经济建设取得了重大的成就，独立的、比较完整的社会主义工业体系已经基本形成，农业生产显著提高。教育、科学、文化等事业有了很大的发展，社会主义思想教育取得了明显的成效。广大人民的生活有了较大的改善。"
     methods := [.literal]
     conclusion := "序言明文指称中国人民解放军。"
     scopeNote := "2018年固定正文序言的相应段；全国Norm暂无此定位，不据历史叙述认定个案权限。" }, peoplesLiberationArmyId⟩

@[legal_model, legal_organization] def peoplesLiberationArmyNames : IdentityNames peoplesLiberationArmyIdentity :=
  ⟨["中国人民解放军"], by decide, by decide, by decide, false, []⟩

/-! ## 第2条第2款：共同的国家权力机关指称 -/

/-- 区别全国人大这一具名机关和地方各级人大的机关类别。 -/
@[legal_model] def statePowerOrganRefs : List OrgRef :=
  [.organization npcOrgId,.organizationType localCongressType]

@[legal_model] def statePowerOrganRefsBinding : LegalModel (List OrgRef) :=
  ⟨{ source := constitutionFamily.source .amended2018 2 "2" "人民行使国家权力的机关是全国人民代表大会和地方各级人民代表大会。"
     methods := [.literal,.systematic]
     conclusion := "本款所称人民行使国家权力的机关是全国人大和地方各级人大。"
     scopeNote := "机关相同与实际行权条件分开。"
     supporting := [⟨npcIdentity.reading.source,.relatedProvision,"全国人大身份。 "⟩,
      ⟨localCongressClass.reading.source,.relatedProvision,"地方人大类别。 "⟩] }, statePowerOrganRefs⟩

@[legal_model] def statePowerOrganRefsMapping : LegalModel.EnumerationMapping statePowerOrganRefsBinding :=
  { entries := [("全国人民代表大会",[.organization npcOrgId]),("地方各级人民代表大会",[.organizationType localCongressType])] }

/-! ## 第3条第3款：由人大产生、负责和受监督的机关类别 -/

@[legal_model] def congressAccountableClasses : List OrgType :=
  [stateAdministrativeType,supervisionType,peopleCourtType,peopleProcuratorateType]

@[legal_model] def congressAccountableClassesBinding : LegalModel (List OrgType) :=
  ⟨{ source := constitutionFamily.source .amended2018 3 "3" "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
     methods := [.literal,.systematic]
     conclusion := "四类机关由相应人大产生、对其负责、受其监督。"
     scopeNote := "不将负责、监督和具体任免权限混同；具体对应层级由有关条文及组织法律确定。" }, congressAccountableClasses⟩

@[legal_model] def congressAccountableClassesMapping : LegalModel.EnumerationMapping congressAccountableClassesBinding :=
  { entries := [("国家行政机关",[stateAdministrativeType]),("监察机关",[supervisionType]),
    ("审判机关",[peopleCourtType]),("检察机关",[peopleProcuratorateType])] }

/-! ## 第29条：国家的武装力量类别 -/

/-- 不把武装力量这一宪法概念等同于某一个具名组织或具体行动指令。 -/
@[legal_model] def armedForcesType : OrgType := ⟨"prc.armed_forces"⟩

@[legal_model] def armedForcesIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 29 "1" "中华人民共和国的武装力量属于人民。它的任务是巩固国防，抵抗侵略，保卫祖国，保卫人民的和平劳动，参加国家建设事业，努力为人民服务。"
     methods := [.literal]
     conclusion := "武装力量属于人民，是本条概括的组织类别。"
     scopeNote := "不从此条推出某具体单位、具体行动或个人权限。" }, armedForcesType⟩

@[legal_model, legal_organization] def armedForcesNames : IdentityNames armedForcesIdentity :=
  ⟨["中华人民共和国的武装力量","武装力量"], by decide, by decide, by decide, false, []⟩

example : statePowerOrganRefs.contains (.organization npcOrgId) = true := by decide
example : statePowerOrganRefs.contains (.organization stateCouncilOrgId) = false := by decide
example : communistPartyId ≠ politicalConsultativeConferenceId := by decide


/-! ## 第1、2、3条的基本原则
这些是宪法对国家性质、权力来源和组织制度的规范性表述，不把政治原则
变成自动裁判或直接的机关职权。具体组织权限和行使权利的法定程序须由
相应条文、配套法律以及外部事实另行证明。 -/

open CnLaw.LegalModel
open CnLaw.Objects (PersonId TemporalPersonCollection PropertyAttribution PropertyCoordination)
open CnLaw.Semantics.Shared.LegalIdentityRelations (TemporalPersonStatus unionPersonRangesAt)
open CnLaw.Semantics.Shared.ActionVocabulary (Action TemporalAction)
open CnLaw.Semantics.Shared.PoliticalConcepts

@[legal_auxiliary "兼容旧接口，引用有确切宪法名称依据的同一组织标识"]
abbrev prcOrgId := CnLaw.Semantics.Shared.StateOrganizations.prcOrgId

open CnLaw.TemporalValidity (Day ProvisionWindow)

formalized_article article1Formalization
  retained_from .enacted1982
  in constitutionFamily with_windows constitutionEditionWindows
  history_suffixes Edition.legacyReviewSuffixes where
  syntax_context {
    @[legal_auxiliary "解释与依该解释成立的归类判据；不凭空给出默认选择"]
    abbrev FundamentalSystemReadingChoice := SelectedReading SystemClassification

    /-! ### 第1条第1款：同一主体的五项属性 -/

    @[legal_model, legal_non_action] inductive StatePrinciple where
      -- AI: Existing Norm inventory uses this wire type. Structured fields supply the values.
      | normField (name : Lean.Name)
      | socialistFundamentalSystem | partyLeadershipCharacteristic (party : OrgId)
      | allPowerToPeople | democraticCentralism
      | centralUnifiedLeadership | localInitiative | localEnthusiasm
      deriving DecidableEq

    private def stateNatureReading : ConceptReading :=
      { aiFields := [.conclusion, .scopeNote, .methods, .externalFacts]
        source := constitutionFamily.source .amended2018 1 "1" "中华人民共和国是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家。"
        methods := [.literal]
        conclusion := "中华人民共和国是国家；工人阶级领导、工农联盟为基础、人民民主专政制度、社会主义性质共同标记同一国家。"
        scopeNote := "工人阶级和工农联盟是人的集合，不作机构识别；本款不直接授予任何机关具体职权。" }

    @[legal_auxiliary "第一款的同文法源定位，供同款各词项复用"]
    private def stateNatureReadings := Versioned.readingsForRetainedSource constitutionFamily
      article1Formalization.retainedEditions stateNatureReading

    @[legal_auxiliary "本款指称工人阶级，但不确定任何人的成员资格"]
    def workerClassFor (Instant : Type) : TemporalPersonCollection Instant CollectiveConcept :=
      ⟨.workerClass, stateNatureReadings, []⟩

    @[legal_auxiliary "本款指称工农联盟，但不假定它是两个成员集合的并集"]
    def workerPeasantAllianceFor (Instant : Type) : TemporalPersonCollection Instant CollectiveConcept :=
      ⟨.workerPeasantAlliance, stateNatureReadings, []⟩

    @[legal_auxiliary "工人作为人的身份属性；本款没有给出完整认定标准"]
    def workerStatus : TemporalPersonStatus :=
      ⟨.worker, stateNatureReadings⟩

    @[legal_auxiliary "农民是人的时变身份；本款没有给出完整认定标准"]
    def peasantStatus : TemporalPersonStatus := ⟨.peasant, stateNatureReadings⟩

    @[legal_auxiliary "工、农是两类参与方；联盟的成员集合独立，不定义为两类的并集"]
    structure WorkerPeasantAllianceModel (Instant : Type) where
      workers : TemporalPersonStatus
      peasants : TemporalPersonStatus
      alliance : TemporalPersonCollection Instant CollectiveConcept

    @[legal_auxiliary "同一条文下两个身份概念与联盟的绑定"]
    def workerPeasantAllianceModelFor (Instant : Type) : WorkerPeasantAllianceModel Instant :=
      ⟨workerStatus, peasantStatus, workerPeasantAllianceFor Instant⟩

    @[legal_auxiliary "只计算已知的同一时点工农候选范围，不填充联盟成员"]
    def workerPeasantCandidatesAt
        (range : TemporalPersonStatus → TemporalMemberSet Instant PersonId) (instant : Instant) :
        Option (PersonId → Prop) :=
      unionPersonRangesAt (range workerStatus) (range peasantStatus) instant

    @[legal_auxiliary "两个已知候选范围的并集化简，不推出联盟成员资格"]
    theorem workerPeasantCandidatesAt_of_known
        (range : TemporalPersonStatus → TemporalMemberSet Instant PersonId) (instant : Instant)
        (workers peasants : PersonId → Prop)
        (hw : range workerStatus instant = some workers) (hp : range peasantStatus instant = some peasants) :
        workerPeasantCandidatesAt range instant = some (fun person => workers person ∨ peasants person) := by
      simp [workerPeasantCandidatesAt, unionPersonRangesAt, TemporalMemberSet.union, TemporalMemberSet.combine, hw, hp]

    @[legal_auxiliary "「国家」的类别身份稳定；这里只登记第一条如何使用这一类别，不给出普遍认定标准"]
    def article1StateCategoryConcept : OrganizationCategory :=
      ⟨stateOrgType, stateNatureReadings.map fun reading => { reading with
        conclusion := "本款把中华人民共和国表述为国家。"
        scopeNote := "只解释本款的国家类别及其指向，不给出其他组织成为国家的判据，也不判断国际承认。" }⟩

    @[legal_auxiliary "采用同版法源确认中华人民共和国的国家类别，不使用抽象名称自行推定"]
    def article1StateCategoryAt (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (organization : TemporalOrganization) (instant : Instant) : FactStatus :=
      let records : List (OrganizationCategoryRecord Instant) :=
        article1StateCategoryConcept.readings.map fun reading =>
          ⟨PRC.id, article1StateCategoryConcept.id, true,
            ⟨fun t => article1Formalization.retainedWindow.statusAtInstant clock t = .inForce⟩, .recorded reading.source⟩
      organization.categoryStatusAt records
        (fun source t => sourceInForce (editionWindowFor? constitutionFamily constitutionEditionWindows) (clock.legalDay t) source)
        article1StateCategoryConcept.id instant

    /-- AI：第一款的法律断言；国家及其五项性质在这个结构中一起声明。 -/
    @[legal_auxiliary "整款的可复用数据结构，不另定法律判断"]
    structure Article1StateNatureAssertion (Group : Type) where
      organization : TemporalOrganization
      category : OrgType
      leadership : Group × TemporalAction
      foundation : FoundationRelation OrgId Group
      politicalSystem : PoliticalSystem
      ideology : IdeologyId
      validity : ProvisionWindow

    @[legal_auxiliary "按实际时点输入社会主义的解释，复用同一共享的思想身份"]
    def socialistIdeologyBy (readingsAt : Instant → IdeologyId → List ConceptReading) (instant : Instant) : Ideology :=
      ⟨.socialism, readingsAt instant .socialism⟩

    @[legal_model, legal_non_action] inductive FundamentalSystemSubject where
      | organization | person deriving DecidableEq

    @[legal_model, legal_non_action] structure StateSystemAttribute where
      state : OrgId
      role : SystemRole
      admissibleClass : IdeologicalSystemClass
      deriving DecidableEq
  }
  syntax_tree constitutionalStateNatureComponents : ReviewTypeBinding
    deriving_model stateNatureStatement (Instant : Type) returns
      (Article1StateNatureAssertion (TemporalPersonCollection Instant CollectiveConcept))
    source_reading stateNatureReading
    from_nodes subject category workers leading alliance regime ideology
    with_value {
      organization := subject
      category := category.id
      leadership := (workers Instant, leading)
      foundation := ⟨subject.id, alliance Instant⟩
      politicalSystem := regime.id
      ideology := ideology
      validity := article1Formalization.retainedWindow }
    review_at Day
    compatibility {
    /-- 按法律时点查询整款值；只把版别窗口通过法律日历投影，不替群体补造时点事实。 -/
    @[legal_auxiliary "法源只给到日；调用方选择具体时点类型与法律日历"]
    def article1StateNatureAtInstant (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (instant : Instant) : Option (Article1StateNatureAssertion (TemporalPersonCollection Instant CollectiveConcept)) :=
      let assertion := (stateNatureStatement Instant).expected
      if assertion.validity.statusAtInstant clock instant = .inForce ∧
          article1StateCategoryAt clock assertion.organization instant = .established then some assertion else none

    example : (article1StateNatureAtInstant (⟨Prod.fst⟩ :
        CnLaw.TemporalValidity.EditionClock (Day × Nat)) (19821203, 23)).isNone = true := by decide
    example : (article1StateNatureAtInstant (⟨Prod.fst⟩ :
        CnLaw.TemporalValidity.EditionClock (Day × Nat)) (19821204, 0)).isSome = true := by decide

    /-- AI: Read one typed property of the named organization at the requested
    instant. Its value comes from the sentence; its evidence is the text in force. -/
    @[legal_auxiliary "AI: Temporal organization property projected from the typed sentence"]
    def article1StateNaturePropertyAt (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (organization : TemporalOrganization)
        (field : ClauseField (Article1StateNatureAssertion
          (TemporalPersonCollection Instant CollectiveConcept)) Value)
        (instant : Instant) : Option (TemporalProperty Instant OrgId Lean.Name Value CnLaw.LawSource.SourceText) := do
      let assertion ← article1StateNatureAtInstant clock instant
      if organization.id != assertion.organization.id then none else
        let current : CnLaw.LawSource.SourceText → Instant → Bool := fun source t =>
          sourceInForce (editionWindowFor? constitutionFamily constitutionEditionWindows)
            (clock.legalDay t) source
        let period : PropertyPeriod Instant := ⟨fun t => assertion.validity.statusAtInstant clock t = .inForce⟩
        let records : Facts Instant OrgId Lean.Name Value := stateNatureReadings.map fun reading =>
          ⟨assertion.organization.id, field.name, field.select assertion, period, .recorded reading.source⟩
        (Facts.readAt records current organization.id field.name instant).unique?

    @[legal_auxiliary "Norm 从同一声明读取不同类型的五项属性，不重填任何法律值"]
    private def stateNatureNormFields : StructuredFields (Article1StateNatureAssertion (TemporalPersonCollection Day CollectiveConcept)) :=
      ⟨[.on ``Article1StateNatureAssertion.category (·.category),
        .on ``Article1StateNatureAssertion.leadership (fun a => (a.leadership.1.id, a.leadership.2.id)),
        .on ``Article1StateNatureAssertion.foundation (fun a => (a.foundation.subject, a.foundation.basis.id)),
        .on ``Article1StateNatureAssertion.politicalSystem (·.politicalSystem),
        .on ``Article1StateNatureAssertion.ideology (·.ideology)], by decide⟩

    @[legal_model] def constitutionalStateNature : LegalModel (List StatePrinciple) :=
      let comparison := stateNatureNormFields.normShape (stateNatureStatement Day)
      ⟨comparison.reading, comparison.expected.map .normField⟩

    /-- 现有组织名称接口的两个只读视图，沿用整款的同一个 Reading，
    不新增独立引文、解释或生效日期。 -/
    @[legal_model] def prcIdentityView : LegalModel OrgId :=
      ⟨(stateNatureStatement Day).reading, CnLaw.Semantics.Shared.StateOrganizations.prcOrgId⟩

    @[legal_model, legal_organization] def prcIdentityNames : IdentityNames prcIdentityView :=
      ⟨["中华人民共和国"], by decide, by decide, by decide, true, []⟩

    @[legal_model] def stateOrgTypeView : LegalModel OrgType :=
      ⟨(stateNatureStatement Day).reading, stateOrgType⟩

    @[legal_model, legal_organization] def stateOrgTypeNames : IdentityNames stateOrgTypeView :=
      ⟨["国家"], by decide, by decide, by decide, false, []⟩

    @[legal_auxiliary "整款性质直接读取时点断言，未确定其他组织有这些性质"]
    def hasRecordedStateNatureAt (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (organization : TemporalOrganization) (instant : Instant) : Prop :=
      organization.id = PRC.id ∧
        (article1StateNaturePropertyAt clock organization (clause_field Article1StateNatureAssertion.category)
          instant).isSome = true

    example (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (organization : TemporalOrganization) (different : organization.id ≠ PRC.id) (instant : Instant) :
        ¬ hasRecordedStateNatureAt clock organization instant := by
      intro h
      exact different h.1

    @[legal_model] def constitutionalStateNatureInForce : LegalModel Prop :=
      ⟨(stateNatureStatement Day).reading, ∀ (Instant : Type)
        (clock : CnLaw.TemporalValidity.EditionClock Instant),
        holdsDuring article1Formalization.retainedWindow clock (hasRecordedStateNatureAt clock PRC)⟩
  }

  history_as article1StateNatureHistory
    syntax_bindings (fun binding _ => binding)
    review_norm_structure constitutionalStateNatureProjection for constitutionalStateNature :=
    let sentence := BoundSentenceSyntax.mk stateNatureStatement (·.organization.id)
    let foundation := CnLaw.Syntax.NodeProjection.field sentence `foundationIntro .modifier (·.foundation)
    .phrase .sentence "用一个判断把五项属性归于中华人民共和国。" [
      .phrase .nominal "句子的主语是中华人民共和国。" [
      (model_word subject : TemporalOrganization := PRC as_value organization =>
        CnLaw.Syntax.classifiedComponent "中华人民共和国" "引用共享国家对象。五项属性（含国家类别）由本款绑定；本款不认定国家成立日期。" organization
          .term [⟨"主体", "仅指共享的中华人民共和国组织身份，不据本款认定成立日期。"⟩] [.conclusion, .scopeFacets])],
      .phrase .predicate "述部由「是」与后续名词短语组成，说明主语的类别及性质。" [
      .word ⟨"是", "relation", "把五项属性（含国家类别）归于同一个可按时点查询的组织。", .polymorphicTerm ``hasRecordedStateNatureAt, [⟨"述谓", "给同一组织标记类别和性质，不表示两个机构相同，也不授予职权。"⟩], [.conclusion, .scopeFacets]⟩,
      .phrase .nominal "所述国家类别和性质共同修饰同一个组织，不是五个不同主体。" [
        .phrase .coordination "并列连接两项性质：由工人阶级领导、以工农联盟为基础。" [
          .phrase .modifier "由「工人」限定「阶级」，「领导」及其后的「的」把这一性质接到同一国家。" [
            .phrase .nominal "「工人阶级」是整体所指的人的集合；工人身份限定阶级的范围，并非直接给出所有成员。" [
            .word ⟨"工人", "qualifier", "以工人身份限定此处所指的阶级。第一款不把工人身份直接等同于阶级成员资格。", .term (⟨(workerClassFor _root_.Unit).id, workerStatus⟩ :
              PropertyAttribution CollectiveConcept TemporalPersonStatus), [⟨"身份限定", "工人身份限定所涉阶级，不直接推出阶级成员资格。"⟩], [.conclusion, .scopeFacets]⟩,
            (model_word workers : ((Time : Type) → TemporalPersonCollection Time CollectiveConcept) := workerClassFor as_value collection =>
              ⟨"阶级", "collective", "这里是人的集合概念，不是组织。成员判据在「工人阶级」短语层核查。", .term (collection _root_.Unit).concept, [⟨"概念范围", "不凭这个词就判定任何人是否属于工人阶级。"⟩], [.conclusion, .scopeFacets]⟩)]
              (some ``workerClassFor),
            (model_word leading : TemporalAction := ⟨.lead, stateNatureReadings⟩ as_value action =>
                CnLaw.Syntax.classifiedComponent "领导" "工人阶级的领导动作；保留同一动作标识并绑定本款解释。" action
                  .term [⟨"动作范围", "限于工人阶级的领导，不直接认定某机关或个人有具体权限。"⟩] [.conclusion, .scopeFacets]),
            (CnLaw.Syntax.NodeProjection.modification sentence `leadership (·.leadership)).classifiedLeaf
              "的" "把工人阶级领导标记为同一国家的性质。" .fromSyntax [⟨"修饰范围", "只把工人阶级领导归为同一国家的性质。"⟩] [.conclusion, .scopeFacets]],
          (CnLaw.Syntax.NodeProjection.coordinationGroup (Rest := fun _ => []) sentence
              `coordination (·.leadership) (·.foundation) (fun _ => ())).classifiedLeaf
              "、" "标记同一并列组；此处已识别的成员是领导性质和基础性质。" .fromSyntax
              [⟨"并列范围", "这一处的范围由句法节点确定；顿号本身不限制组的成员数，也不表示互为条件。"⟩] [.conclusion, .scopeFacets],
          .phrase .modifier "「以……为基础」以工农联盟为宾语，整个短语修饰同一国家。" [
            .projected foundation.leaf
              ⟨"以", "relation", "引出「以……为基础」的关系，后接作为基础的对象。", .fromSyntax, [⟨"关系起点", "仅在「以……为基础」结构中引出作为基础的工农联盟。"⟩], [.conclusion, .scopeFacets]⟩,
            .phrase .nominal "「工农联盟」是一个整体；展开内部构词不等于把它认定为两个集合的并集。" [
              .phrase .coordination "「工」和「农」并列，分别指工人和农民。" [
                .word (CnLaw.Syntax.classifiedComponent "工" "指工人，复用「工人阶级」中的同一个时变身份。" workerStatus
                  .term [⟨"身份范围", "用于识别同一时点的工人候选，不直接认定联盟成员。"⟩] [.conclusion, .scopeFacets]),
                .word (CnLaw.Syntax.classifiedComponent "农" "指农民，复用时变个人身份；本款不规定具体认定标准。" peasantStatus
                  .term [⟨"身份范围", "用于识别同一时点的农民候选，不直接认定联盟成员。"⟩] [.conclusion, .scopeFacets])],
              (model_word alliance : ((Time : Type) → TemporalPersonCollection Time CollectiveConcept) := workerPeasantAllianceFor as_value collection =>
                ⟨"联盟", "collective", "标示工、农构成联盟；联盟实际成员不由这个词确定。", .term (collection _root_.Unit).concept,
                  [⟨"概念范围", "联盟的参与方与成员范围在「工农联盟」短语层核查。"⟩], [.conclusion, .scopeFacets]⟩)]
              (some ``workerPeasantAllianceModelFor)
              [("若同一时点两类人的范围都有依据，可以算出候选人的并集；这不是联盟成员结论。",
                ``workerPeasantCandidatesAt_of_known)],
            .projected (foundation.atSlot `foundationLink).leaf
              ⟨"为", "relation", "与「以」配对，连接工农联盟和基础限定。", .fromSyntax, [⟨"关系连接", "与「以」配对，把工农联盟接到基础限定，不是独立的等同判断。"⟩], [.conclusion, .scopeFacets]⟩,
            .word ⟨"基础", "qualifier", "限定工农联盟与国家的基础关系；按时点读取本款解释。", .term (⟨.foundation, stateNatureReadings⟩ : TemporalQualifier), [⟨"限定范围", "只限定工农联盟相对于国家的基础关系，不是第二款的根本制度。"⟩], [.conclusion, .scopeFacets]⟩,
            (CnLaw.Syntax.NodeProjection.modification sentence `foundation (·.foundation)).classifiedLeaf
              "的" "把工农联盟为基础标记为同一国家的性质。" .fromSyntax [⟨"修饰范围", "只把以工农联盟为基础归为同一国家的性质。"⟩] [.conclusion, .scopeFacets]]],
        .phrase .modifier "「人民民主专政」整体经「的」修饰国家，不拆成若干独立性质。" [
          (model_word regime : PoliticalSystemConcept := ⟨.peoplesDemocraticDictatorship, stateNatureReadings⟩ as_value system =>
            CnLaw.Syntax.classifiedComponent "人民民主专政" "对象类别是政治制度。" system
            .term [⟨"概念范围", "指人民民主专政这一政治制度，不从词项推出具体机关权限。"⟩] [.conclusion, .scopeFacets]),
          (CnLaw.Syntax.NodeProjection.modification sentence `politicalSystem
              (Value := fun _ => PoliticalSystem) (·.politicalSystem)).classifiedFixedLeaf
              "的" "把人民民主专政制度标记为同一国家的性质。" .fromSyntax [⟨"修饰范围", "只把人民民主专政这一制度归为同一国家的性质。"⟩] [.conclusion, .scopeFacets]],
        (model_word ideology : IdeologyId := IdeologyId.socialism as_value _ideology =>
          ⟨"社会主义", "ideology", "此词项引用同一时变社会主义概念；具体含义按查询时点和法源取得。", .polymorphicTerm ``socialistIdeologyBy, [⟨"概念范围", "指国家性质中的时变社会主义概念，具体含义按时点和法源核对，不指制度集合。"⟩], [.conclusion, .scopeFacets]⟩),
        (model_word category : OrganizationCategory := article1StateCategoryConcept as_value concept =>
          ⟨"国家", "organizationType", "「国家」是本款赋予该组织的类别属性，不是另一个组织。", .term concept, [⟨"类别范围", "本款只给该组织作明文归类；国家类别的含义可依法源和时点区分，本款不是其他组织的认定标准。"⟩], [.conclusion, .scopeFacets]⟩)]],
      .word ⟨"。", "punctuation", "句号标记本句结束。", .term ("。" : String), [⟨"句法范围", "只标记本句边界；法律适用范围见整句节点。"⟩], [.scopeFacets]⟩]
      (some ``stateNatureStatement) (scope := [("主体与类别", "声明只归于共享中华人民共和国对象；国家是五项属性中的组织类别，不是另一个组织。"),
        ("领导与基础", "工人阶级的领导与以工农联盟为基础并列，均指向同一国家；两者是人的集合，不据本款认定具体成员。"),
        ("政治制度与主义", "人民民主专政是政治制度性质；社会主义是主义性质。概念身份与按时点所采的具体解释分开。"),
        ("时间与边界", "法律日历只用于选用留存的规范文本，不据日期补造具体时刻、国家成立日、成员名单或机关职权。")])

  syntax_tree fundamentalSystemComponents : Article1Paragraph2ReviewComponent
    compose_model fundamentalSystemStatement returns StateSystemAttribute
      source_reading {
    aiFields := [.conclusion, .scopeNote, .methods, .externalFacts]
    source := constitutionFamily.source .amended2018 1 "2" "社会主义制度是中华人民共和国的根本制度。"
    methods := [.literal],conclusion := "社会主义制度为国家根本制度。"
    scopeNote := "制度性质为宪法规范表述，不定义任何具体组织或制裁。" }
      from_nodes classification owner role
      with_value ⟨owner.id, role, classification⟩
  history_as article1FundamentalSystemHistory :=
    .phrase .sentence "用「是」把社会主义制度与中华人民共和国的根本制度联系起来。" [
      .phrase .nominal "「社会主义」在左侧限定所指的制度范围。" [
        .word ⟨"社会主义", "setCriterion", "词项表示时变概念对象；按实际时点另查既有通用解释，不把查询结果当作词项的类型。", .typed (.ideology .socialism) (.polymorphicTerm ``socialistIdeologyBy), [⟨"概念范围", "指首句用于制度归类的时变社会主义概念，不是制度集合本身。"⟩], [.conclusion, .scopeFacets]⟩,
        (model_word classification : IdeologicalSystemClass := socialistSystemClass
          at_slot (⟨`fundamentalClass, .nominal⟩ : CnLaw.Syntax.Anchor) as_value classified =>
          ⟨"制度", "system", "指延续于该短语中的制度分类；整组制度的判定在「社会主义制度」短语核查。", .typed
          (.classifiedSystemFamily classified) (.term classified),
          [⟨"概念范围", "区分制度归类条件与按条件求得的制度集合。"⟩], [.conclusion, .scopeFacets]⟩)]
        (some ``socialistSystemSetAt),
      .phrase .predicate "述部把制度集合与中华人民共和国的根本制度属性相联系；不产生单个制度等同于集合的结论。" [
        .word ⟨"是", "relation", "在该句的沿用效力范围内按时点比较：按该时点所选解释得到的社会主义制度集合，与根本制度集合相等。",
          .typed (.systemAttribution fundamentalSystemStatement.expected article1Formalization.retainedWindow)
          (.termWithExamples (fun (socialist fundamental : PoliticalSystemSet) => socialist = fundamental) [
          ⟨"若本句的集合等式成立，且所选解释在该时点只指有据识别的中国特色社会主义制度 S，两侧的制度集合都是 {S}。",
          _, @fundamentalSetIsDatedChineseSingleton⟩,
          ⟨"若本句在参考时点的集合等式成立，且所选解释涵盖核对范围内此前曾实行的全部中国特色社会主义制度，则这些制度都属于参考时点的根本制度集合；不表示本版宪法追溯生效。",
          _, @historicalChineseSystemIsFundamental⟩]), [⟨"述谓", "按时点和所选解释比较两个制度集合是否相等，不判断单个制度与集合是否相等。"⟩], [.conclusion, .scopeFacets]⟩,
        .phrase .nominal "右侧所指是中华人民共和国的根本制度，不是一般的制度类别。" [
          .phrase .modifier "「的」把后面的制度属性归属于中华人民共和国。" [
            (model_word owner : TemporalOrganization := PRC as_value subject =>
              CnLaw.Syntax.classifiedComponent "中华人民共和国" "与第1款引用同一个共享国家对象。" subject
          (fun organization => .typed (.stateOrganization organization) (.term organization)) [⟨"主体", "只指拥有根本制度属性的共享中华人民共和国对象。"⟩] [.conclusion, .scopeFacets]),
            .word ⟨"的", "modification", "将根本制度属性归于中华人民共和国。", .typed
              (.possessive ⟨PRC.id, fundamentalSystemStatement.expected⟩)
              (.term (⟨PRC.id, fundamentalSystemStatement.expected⟩ : PropertyAttribution OrgId StateSystemAttribute)), [⟨"归属", "只把根本制度属性归给中华人民共和国，不在此处确定属性值。"⟩], [.conclusion, .scopeFacets]⟩],
          (model_word role : SystemRole := SystemRole.fundamental as_value name =>
            ⟨"根本", "qualifier", "限定中华人民共和国的制度属性为根本地位；按时点读取首句解释。", .typed (.fundamentalRole name) (.term (⟨.fundamental, (Versioned.EditionCase.fromModel (family := constitutionFamily)
            article1Formalization.retainedEditions fundamentalSystemStatement).readings⟩ : TemporalQualifier)), [⟨"限定范围", "只限定中华人民共和国的制度属性具有根本地位，不给一般社会主义制度划分类别。"⟩], [.conclusion, .scopeFacets]⟩),
          .word ⟨"制度", "systemAttribute", "这里是制度属性，不是单一制度。具体集合由包含主体和限定词的短语读取。", .typed
            (.systemAttribute fundamentalSystemStatement.expected) (.term fundamentalSystemStatement.expected),
            [⟨"属性范围", "不能单从「制度」一词推定其值或成员数量。"⟩], [.conclusion, .scopeFacets]⟩]
          (some ``fundamentalSystemsAt)],
      .word ⟨"。", "punctuation", "句号标记本句结束。", .typed .sentenceEnd (.term ("。" : String)), [⟨"句法范围", "只标记本句边界；法律适用范围见整句节点。"⟩], [.scopeFacets]⟩]
      (some ``fundamentalSentenceAt) (scope := [
        ("主体", "中华人民共和国；只讨论该国的根本制度属性。"),
        ("制度范围", "按行为或查询时点明示选定社会主义的解释和归类判据，比较该集合与根本制度集合。"),
        ("必要依据", "该时点的概念解释、归类判据与根本制度记录均须有有效法源；缺一不作确定判断。")])

  syntax_context {
    @[legal_model, legal_non_action] structure SystemProhibitionRule where
      normState : OrgId
      action : Action
      systemKind : IdeologicalSystemClass
      deriving DecidableEq

    /-- 可逐句对照的结构描述；时间条件另由同一个效力对象保存。 -/
    @[legal_model, legal_non_action] inductive Article1Paragraph2Statement where
      | fundamentalSystem (designation : StateSystemAttribute)
      | essentialCharacteristic (leader : OrgId) (act : Action)
      | prohibition (rule : SystemProhibitionRule)
      deriving DecidableEq

    open CnLaw.Semantics.Shared.LegalIdentityRelations
    open CnLaw.Interpretation (Candidate)

    /-- 行为主体是具体的组织或个人，不是两个类别标签。 -/
    @[legal_model] abbrev SystemProhibitionActor := OrgId ⊕ CnLaw.Objects.PersonId

    @[legal_model, legal_non_action] structure ProhibitedSystemAct where
      actor : SystemProhibitionActor
      state : OrgId
      action : Action
      target : IdeologicalSystemClass
      deriving DecidableEq

    /-- 特征以主义身份为主体，限定与特征值分开。 -/
    @[legal_auxiliary "主义的时变属性；不把主义身份替换成具体制度身份"]
    abbrev IdeologyFeature :=
      TemporalProperty Day IdeologyId (DegreeAdverbKind × QualifierKind) (OrgId × Action) CnLaw.LawSource.SourceText

    @[legal_model, legal_non_action] inductive Article1Paragraph2Component where
      | classifiedSystemFamily (value : IdeologicalSystemClass)
      | organization (id : OrgId)
      | stateOrganization (state : TemporalOrganization)
      | ideology (value : IdeologyId)
      | action (value : TemporalAction)
      | subjectClass (value : FundamentalSystemSubject)
      | predication (feature : IdeologyFeature)
      | possessive (attribution : PropertyAttribution OrgId StateSystemAttribute)
      | fundamentalRole (role : SystemRole)
      | systemAttribution (designation : StateSystemAttribute) (window : ProvisionWindow)
      | systemAttribute (designation : StateSystemAttribute)
      | ideologyFeature (value : IdeologyFeature)
      | degreeAdverb (value : TemporalDegreeAdverb)
      | essentialQualifier (value : TemporalQualifier)
      | featureQualification (attribution : PropertyAttribution IdeologyFeature DegreeQualification)
      | universalScope (window : ProvisionWindow)
      | disjunction (left right : FundamentalSystemSubject)
      | prohibitiveForce (rule : SystemProhibitionRule)
      | sentenceEnd

    @[legal_model, legal_non_action] structure SystemProhibitionCase (Instant : Type) where
      conduct : ProhibitedSystemAct
      instant : Instant
      clock : CnLaw.TemporalValidity.EditionClock Instant
      history : IdentityHistory Instant CnLaw.LawSource.SourceText
      sourceValid : CnLaw.LawSource.SourceText → Instant → Bool

    /-- AI: Candidate membership and classification use the actual event instant.
    The legal calendar is read only for validity windows that were recorded by day. -/
    @[legal_model, legal_non_action] structure Article1ProtectionTargetCase (Instant : Type) where
      instant : Instant
      clock : CnLaw.TemporalValidity.EditionClock Instant
      target : PoliticalSystemId
      classification : ClassificationEvidence Instant IdeologyId SystemClassification
      knownMembersAt : TemporalMemberSet Instant PoliticalSystemId
      choice : Instant → Option FundamentalSystemReadingChoice
      chineseChoice : Instant → Option FundamentalSystemReadingChoice
      systemFacts : Facts Instant OrgId SystemRole PoliticalSystemId

    -- AI: The fixed review payload needs one concrete type. Signed ticks carry sub-day
    -- instants without picking a calendar; callers of each candidate choose their own type.
    @[legal_model, legal_non_action] inductive Article1Paragraph2ReviewComponent where
      | ordinary (value : Article1Paragraph2Component)
      | typed (value : Article1Paragraph2Component) (binding : ReviewTypeBinding)
      | alternatives (value : Article1Paragraph2Component)
          (first second : LegalModel (Candidate (SystemProhibitionCase Int))) (binding : ReviewTypeBinding)
      | targetAlternatives (value : Article1Paragraph2Component)
          (general atDate : LegalModel (Candidate (Article1ProtectionTargetCase Int))) (binding : ReviewTypeBinding)

    private def partyLeadershipReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
      {
        aiFields := [.conclusion, .scopeNote, .methods, .externalFacts]
        source := constitutionFamily.source .amended2018 1 "2" "中国共产党领导是中国特色社会主义最本质的特征。"
        methods := [.literal],conclusion := "中国共产党领导是中国特色社会主义最本质的特征。"
        scopeNote := "使用既有具名政治组织身份；不产生本条未具体列明的国家职权。" }

    @[legal_auxiliary "AI：同一法源下由程度副词与本质性限定组合而成"]
    def essentialFeatureQualification : DegreeQualification :=
      ⟨⟨.superlative, [partyLeadershipReading]⟩, ⟨.essential, [partyLeadershipReading]⟩⟩
  }

  syntax_tree partyLeadershipComponents : Article1Paragraph2ReviewComponent
    compose_model partyLeadershipStatement returns IdeologyFeature
      source_reading partyLeadershipReading
      from_phrase partyLeadershipSubject : (OrgId × Action) :=
        CnLaw.Syntax.ComposedPhrase.binary (Component := Article1Paragraph2ReviewComponent) .nominal "「中国共产党领导」整体是这一断定的左项；领导的主体是中国共产党。"
          (CnLaw.Syntax.ComposedPhrase.word CPC (fun organization =>
            CnLaw.Syntax.classifiedComponent "中国共产党" "领导动作的主体是同一个共享时变组织；其身份与时点事实分开。" organization
              (fun organization => .typed (.organization organization.id) (.term organization))
              [⟨"主体", "只认定这句所指的领导主体，不从条文新增的日期推定组织成立，也不据此推定组织类别或具体职权。"⟩] [.conclusion, .scopeFacets]))
          (CnLaw.Syntax.ComposedPhrase.word (⟨.lead, [partyLeadershipReading]⟩ : TemporalAction) (fun action =>
            ⟨"领导", "action", "党的领导动作，按该句法源核对解释；不推定具体职权。", .typed (.action action) (.term action),
              [⟨"动作范围", "指被第二句规定为最本质特征的党的领导，不推定某项具体职权。"⟩], [.conclusion, .scopeFacets]⟩))
          (fun organization action => (organization.id, action.id))
      with_value (fun leadership => {
        subject := .socialismWithChineseCharacteristics
        key := (essentialFeatureQualification.degree.id, essentialFeatureQualification.qualifier.id)
        value := leadership
        period := PropertyPeriod.ofDays edition2018.validityWindow.begins (edition2018.validityWindow.ending.map Prod.fst)
        basis := .interpreted partyLeadershipReading })
  at .retained (Versioned.editionsAtCitation constitutionFamily partyLeadershipReading.source)
    in constitutionFamily history_as article1LeadershipHistory :=
    .phrase .sentence "用「是」把中国共产党领导与中国特色社会主义的最本质特征相联系。" [
      partyLeadershipSubject.syntaxTree,
      .phrase .predicate "「是」连接左项与右项特征，不把组织本身等同于特征。" [
        .word ⟨"是", "relation", "把中国共产党领导赋为该特征的值；本词项不承载整句的时效命题。", .typed (.predication partyLeadershipStatement.expected) (.term (fun (feature : Option (OrgId × Action)) (leader : OrgId) (act : Action) =>
          feature = some (leader, act))), [⟨"述谓", "把党的领导赋为该特征的值，不表示两个制度集合相等。"⟩], [.conclusion, .scopeFacets]⟩,
        .phrase .nominal "「中国特色社会主义」是右项特征所属的对象；「最本质」进一步限定该特征。" [
          .word ⟨"中国特色社会主义", "referent", "与既有主义概念共用身份和解释；特征由同一时变对象按时点查询，不指某日实行的具体制度。", .typed (.ideology .socialismWithChineseCharacteristics) (.termAtType (fun Instant (readingsAt : Instant → IdeologyId → List ConceptReading)
              (clock : CnLaw.TemporalValidity.EditionClock Instant) (instant : Instant) =>
              (⟨partyLeadershipStatement.expected.subject, readingsAt instant partyLeadershipStatement.expected.subject,
                [partyLeadershipStatement.expected.reindex clock.legalDay]⟩ :
                TemporalObject Instant IdeologyId (DegreeAdverbKind × QualifierKind) (OrgId × Action)
                  CnLaw.LawSource.SourceText))), [⟨"概念范围", "指时变中国特色社会主义这个主义概念，不指某时点实行的一项具体制度。"⟩], [.conclusion, .scopeFacets]⟩,
          .phrase .modifier "「最」限定「本质」的程度，「最本质」修饰「特征」。" [
            .word ⟨"最", "degreeAdverb", "最高程度副词，修饰本质性，不规定数值门槛或唯一最高项。", .typed (.degreeAdverb essentialFeatureQualification.degree) (.term essentialFeatureQualification.degree), [⟨"程度范围", "只限定本质程度，不给出数值门槛，也不据此证明唯一。"⟩], [.conclusion, .scopeFacets]⟩,
            .word ⟨"本质", "qualifier", "本质性是对特征的定性限定；本句另由程度副词修饰它。", .typed (.essentialQualifier essentialFeatureQualification.qualifier) (.term essentialFeatureQualification.qualifier), [⟨"限定范围", "限定特征是否本质；程度由「最」另行限定。"⟩], [.conclusion, .scopeFacets]⟩,
            .word ⟨"的", "modification", "把由最和本质组合成的限定接到特征上。", .typed (.featureQualification ⟨partyLeadershipStatement.expected, essentialFeatureQualification⟩) (.termAtType (fun Instant (clock : CnLaw.TemporalValidity.EditionClock Instant) =>
              (⟨partyLeadershipStatement.expected.reindex clock.legalDay, essentialFeatureQualification⟩ :
                PropertyAttribution
                  (TemporalProperty Instant IdeologyId (DegreeAdverbKind × QualifierKind) (OrgId × Action)
                    CnLaw.LawSource.SourceText) DegreeQualification))), [⟨"修饰范围", "把「最本质」这一限定接到特征上，不改变主义对象的身份。"⟩], [.conclusion, .scopeFacets]⟩],
          .word ⟨"特征", "property", "中国特色社会主义的时变属性；限定为最本质，属性值为中国共产党领导。", .typed (.ideologyFeature partyLeadershipStatement.expected) (.termAtType (fun Instant (clock : CnLaw.TemporalValidity.EditionClock Instant) =>
            partyLeadershipStatement.expected.reindex clock.legalDay)), [⟨"属性范围", "只指中国特色社会主义在相应时点的最本质特征，不将党的领导等同于该主义。"⟩], [.conclusion, .scopeFacets]⟩]],
      .word ⟨"。", "punctuation", "句号标记本句结束。", .typed .sentenceEnd (.term ("。" : String)), [⟨"句法范围", "只标记本句边界；法律适用范围见整句节点。"⟩], [.scopeFacets]⟩]
      (some ``leadershipSentenceAt) (scope := [
        ("对象", "同一时变的中国特色社会主义概念，不要求输入某一具体制度。"),
        ("性质", "中国共产党领导这一属性值，受「最本质」限定；不推定具体职权。"),
        ("必要依据", "同款新增中句须在该时点有效；无有效属性记录不视为否定。")])

  syntax_context {
    @[legal_auxiliary "选择已绑定的候选解释，不表示条文列举了两个制度名称"] inductive Article1ProtectionTarget where
      | socialistClass | chineseSystemAtDate
      deriving DecidableEq

    @[legal_auxiliary "同款新增中句是该项限缩候选的必要语境；不是把前句结论强加给末句"]
    def protectionReadingContext : RequiredEditionContext :=
      RequiredEditionContext.fromModel partyLeadershipStatement edition2018.validityWindow

    open CnLaw.Semantics.Shared.LegalIdentityRelations

    /-- 是否加上两个候选主体条件可独立选择，不以国籍或登记推定适用地域。 -/
    @[legal_model, legal_non_action] structure Article1ActorScope where
      requireChinaRegistration : Bool
      requireChineseNationality : Bool

    /-- AI：所选主体解释只产生对应身份条件，两种查询共用这个条件。 -/
    @[legal_auxiliary "AI：从所选主体解释投影出统一的可选身份条件"]
    private def Article1ActorScope.requirement (scope : Article1ActorScope) :
        SystemProhibitionActor → Option IdentityRequirement
      | .inl org => if scope.requireChinaRegistration then some (.organizationRegistration org PRC.id) else none
      | .inr person => if scope.requireChineseNationality then some (.nationality person PRC.id) else none

    @[legal_auxiliary "AI：在身份事实已给定时，把共享主体条件解释为命题"]
    def Article1ActorScope.eligible (scope : Article1ActorScope)
        (registration : OrganizationRegistration) (nationality : Nationality)
        (actor : SystemProhibitionActor) : Prop :=
      match scope.requirement actor with
      | none => True
      | some condition => condition.holds registration nationality

    @[legal_auxiliary "AI：用实际时点的记录核对同一主体条件；缺记录保持待核"]
    def Article1ActorScope.conditionAtInstant (scope : Article1ActorScope)
        (history : IdentityHistory Instant CnLaw.LawSource.SourceText)
        (readingApplies : ConceptReading → Instant → Bool)
        (instant : Instant) (actor : SystemProhibitionActor) : ScopeCondition IdentityRequirement :=
      match scope.requirement actor with
      | none => .established
      | some requirement =>
        let status := match requirement with
          | .organizationRegistration org state => history.registrationAt readingApplies org state instant
          | .nationality person state => history.nationalityAt readingApplies person state instant
        match status with
        | .established => .established
        | .negated => .excluded
        | .undetermined => .requires requirement

    private def systemProhibitionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
      {
        aiFields := [.conclusion, .scopeNote, .methods, .externalFacts]
        source := constitutionFamily.source .amended2018 1 "2" "禁止任何组织或者个人破坏社会主义制度。"
        methods := [.literal],conclusion := "任何组织或者个人均不得破坏社会主义制度。"
        scopeNote := "是否构成具体破坏及法律责任须另依法源认定。"
        externalFacts := ["具体行为及适用法律的破坏行为认定。"] }

    example : CPC.id = cpcOrgId ∧ CPC.id ≠ PRC.id := ⟨rfl, by decide⟩
    example (instant : Instant) :
        CPC.categoryStatusAt [] (fun _ _ => true) stateOrgType instant = .undetermined := rfl
  }

  syntax_tree fundamentalSystemProhibitionComponents : Article1Paragraph2ReviewComponent
    compose_model fundamentalSystemProhibition returns SystemProhibitionRule
      source_reading systemProhibitionReading
      from_nodes action
      with_value ⟨PRC.id, action.id, fundamentalSystemComponents.classification⟩
  history_as article1ProhibitionHistory
  review_using (fun components source =>
      let contextual := protectionReadingContext.admittedIn source
        (article1LeadershipHistory.rules.map (·.reading.source))
      components.filterMap fun c =>
        match c.value with
        | .alternatives value first second binding =>
          let rebase := candidateAtRetainedSource? (fun s (c : SystemProhibitionCase Int) =>
            sourceInForce (editionWindowFor? constitutionFamily constitutionEditionWindows) (c.clock.legalDay c.instant) s = true) source
          match rebase first, rebase second with
          | some left, some right => some { c with value := .alternatives value left right binding }
          | _, _ => none
        | .targetAlternatives value first second binding =>
          if contextual then
            let rebase := candidateAtRetainedSource? (fun s (c : Article1ProtectionTargetCase Int) =>
              sourceInForce (editionWindowFor? constitutionFamily constitutionEditionWindows) (c.clock.legalDay c.instant) s = true) source
            match rebase first, rebase second with
            | some left, some right => some { c with value := .targetAlternatives value left right binding }
            | _, _ => none
          else
            some { c with
              explanation := "与款首共用同一时点所选解释下的社会主义制度集合；本版不登记依赖以后法源的限缩读法。"
              scopeFacets := [⟨"客体范围", "只使用与款首共用的社会主义制度集合；本版不登记需由后版第二句支持的限缩读法。"⟩]
              value := .typed value (.polymorphicTerm ``socialistSystemSetAt) }
        | .typed (.prohibitiveForce _) _ | .typed .sentenceEnd _ =>
          some (if contextual then c else { c with scopeFacets := prohibitionScope false })
        | _ => some c)
    subreadings_by (fun (component : Article1Paragraph2ReviewComponent) =>
      match component with
      | .alternatives _ first second _ | .targetAlternatives _ first second _ =>
        [CnLaw.Syntax.ArticleSubreading.ofCandidate first, CnLaw.Syntax.ArticleSubreading.ofCandidate second]
      | _ => [])
 :=
    .phrase .sentence "整句禁止所述主体破坏所指的社会主义制度；主体条件与制度范围可以分别解释。" [
      .phrase .predicate "「禁止」作用于其后的行为描述，不是在枚举两类主体的处罚。" [
        .word ⟨"禁止", "modality", "这条禁令属于中华人民共和国宪法；针对后述行为，不把中华人民共和国当作破坏行为的主体。", .typed (.prohibitiveForce fundamentalSystemProhibition.expected) (.term fundamentalSystemProhibition.expected), (prohibitionScope true), [.conclusion, .scopeFacets]⟩,
        .phrase .nominal "「任何」限定其后的主体范围，不修饰制度。" [
          .word ⟨"任何", "quantifier", "Lean 以 ∀ 量化满足所选条件的每个具体组织或个人；该禁止属于中华人民共和国宪法，不预先选定制度的指称范围。",
            .typed (.universalScope article1Formalization.retainedWindow)
            (.polymorphicTerm ``prohibitionThroughout),
            [⟨"量化", "逐一覆盖该解释下的具体组织或个人，而不是只比较两个主体类别。"⟩,
            ⟨"条件", "限缩时核对行为时点的组织登记或个人国籍；未核事实保留为具体条件。"⟩], [.conclusion, .scopeFacets]⟩,
          .phrase .coordination "「或者」把组织与个人连接为可分别满足的主体分支。" [
            .word ⟨"组织", "subject", "一种主体类别，不是某个具名组织。", .alternatives (.subjectClass .organization) allOrganizationsScope chinaRegisteredOrganizationsScope
              (.alternativePolymorphicTerm ``Article1ActorScope.conditionAtInstant), [⟨"主体类别", "指禁令中的组织主体；是否要求中国登记由所选候选解释决定。"⟩], [.conclusion, .scopeFacets]⟩,
            .word ⟨"或者", "coordination", "任一主体类别即落入范围，不要求同时属于两类。", .ordinary (.disjunction .organization .person), [⟨"并列范围", "组织或个人满足其一即可进入对应主体范围，不要求兼具两类身份。"⟩], [.conclusion, .scopeFacets]⟩,
            .word ⟨"个人", "subject", "与组织并列的主体类别。", .alternatives (.subjectClass .person) allPersonsScope chineseNationalsScope
              (.alternativePolymorphicTerm ``Article1ActorScope.conditionAtInstant), [⟨"主体类别", "指禁令中的个人主体；是否要求中国国籍由所选候选解释决定。"⟩], [.conclusion, .scopeFacets]⟩]],
        .phrase .predicate "「破坏」及其宾语构成被禁止的行为；不在这一层判定什么实际行为构成破坏。" [
          (model_word action : TemporalAction := ⟨.undermine, Versioned.readingsForRetainedSource constitutionFamily
                article1Formalization.retainedEditions systemProhibitionReading⟩ as_value act =>
            ⟨"破坏", "action", "禁令所指的动作；按时点和法源查询解释，具体事实是否构成破坏须另核。",
              .typed (.action act) (.term act), [⟨"动作范围", "只指禁令中的破坏动作，个案是否构成破坏另须核对。"⟩],
              [.conclusion, .scopeFacets]⟩),
          .phrase .nominal "「社会主义制度」整体是「破坏」的宾语；这一句法关系本身不决定它指哪些制度。" [
            .word ⟨"社会主义", "setCriterion", "和首句复用同一时点的社会主义含义；不因处于末句而另造认识标准。", .typed (.ideology .socialism) (.polymorphicTerm ``socialistIdeologyBy), [⟨"概念范围", "复用首句的时变社会主义概念，不单凭该词项确定禁令客体。"⟩], [.conclusion, .scopeFacets]⟩,
            (
              let targetScope (reading : Article1ProtectionTarget) (c : Article1ProtectionTargetCase Int) : Prop :=
                article1Formalization.retainedWindow.statusAtInstant c.clock c.instant = .inForce ∧
                ∃ members : PoliticalSystemSet,
                  reading.setsAtInstant c.clock c.classification c.knownMembersAt
                    c.choice c.chineseChoice c.systemFacts c.instant members ∧ members c.target

              let protectionTargetCandidate (tag conclusion note : String) (reading : Article1ProtectionTarget) :
                  ConceptReading × Candidate (Article1ProtectionTargetCase Int) :=
                ⟨{ fundamentalSystemProhibition.reading with
                    conclusion := conclusion
                    aiFields := [.conclusion, .scopeNote, .methods, .scopeEffect, .assumptions]
                    scopeNote := note
                    assumptions := ["竞争解释，未由有权解释确认；只改变行为对象的指代。"] },
                  { id := tag
                    provisionId := "cn_01_001:2018-03-11:1:2"
                    methods := [.literal, .systematic]
                    basis := { kind := .statutoryText, sourceTitle := "中华人民共和国宪法第1条第2款" }
                    status := .unverified
                    applies := targetScope reading
                    holds := targetScope reading }⟩

              let general : LegalModel (Candidate (Article1ProtectionTargetCase Int)) :=
                let c := protectionTargetCandidate "art1.2.system.general" "社会主义制度集合中的任何制度"
                  "沿用首句同一个按时点选择的社会主义解释和归类判据；每个选择单独判断，不限定为中国当时的一项制度。" .socialistClass
                ⟨c.1, c.2⟩

              let restricted : LegalModel (Candidate (Article1ProtectionTargetCase Int)) :=
                let candidate := protectionTargetCandidate "art1.2.system.chinese-characteristics-at-date"
                  "行为时点的中国特色社会主义制度"
                  "把同款2018年新增中句作为此限缩读法的体系解释依据，不表示中句已明定限缩。须另证行为时点实行的制度及两项归类。" .chineseSystemAtDate
                ⟨{ candidate.1 with
                    methods := [.systematic]
                    scopeEffect := some .restricted
                    supporting := [⟨protectionReadingContext.source, .relatedProvision,
                      "2018年新增中句提供同款解释语境；不独立证明末句应当限缩。"⟩] },
                  { candidate.2 with methods := [.systematic] }⟩
              .citing ⟨`citedSystem, .nominal⟩ ⟨"制度", "system", "一般读法与首句共用同一时点所选解释下的社会主义制度集合；另可限于当时的中国特色社会主义制度。", .targetAlternatives (.classifiedSystemFamily socialistSystemClass) general restricted
                (.alternativePolymorphicTerm ``Article1ProtectionTarget.setsAtInstant), [⟨"客体范围", "一般读法复用首句的社会主义制度集合；限缩读法须有同版第二句的依据。"⟩], [.conclusion, .scopeFacets]⟩
                (fun citing =>
                      match candidateAtRetainedSource? (fun s (c : Article1ProtectionTargetCase Int) =>
                          sourceInForce (editionWindowFor? constitutionFamily constitutionEditionWindows) (c.clock.legalDay c.instant) s = true) citing general,
                        fundamentalSystemComponents.syntax.resolveFieldAt? `fundamentalClass
                          (clause_field StateSystemAttribute.admissibleClass) citing .sameEdition article1FundamentalSystemHistory.rules with
                      | some reading, some use => [CnLaw.Syntax.ArticleFieldUse.of `citedSystem reading use]
                      | _, _ => []))]]],
      .word ⟨"。", "punctuation", "句号标记本句结束。", .typed .sentenceEnd (.term ("。" : String)), [⟨"句法范围", "只标记本句边界；法律适用范围见整句节点。"⟩], [.scopeFacets]⟩]
      (some ``prohibitionSentenceAt) (scope := (prohibitionScope true |>.map fun facet => (facet.label, facet.description)))

  syntax_context {
    /-- 第二款的三句是同一法源下的整体；分句视图保留各自的 Norm 定位。 -/
    @[legal_model] def constitutionalArticle1Paragraph2 : LegalModel (List Article1Paragraph2Statement) :=
      ⟨{ source := constitutionFamily.source .amended2018 1 "2"
           (fundamentalSystemStatement.quotation ++ partyLeadershipStatement.quotation ++
             fundamentalSystemProhibition.quotation)
         methods := [.literal]
         conclusion := "本款同时陈述制度地位、领导特征和保护该制度的禁止规范。"
         scopeNote := "此处登记 2018 年版整款文本。各句的起效范围按各自法源及沿用记录判断，不把版别日期当作三句共同的起效日期。此登记不认定具体行为或制裁。" },
        [.fundamentalSystem fundamentalSystemStatement.expected,
          .essentialCharacteristic partyLeadershipStatement.expected.value.1 partyLeadershipStatement.expected.value.2,
          .prohibition fundamentalSystemProhibition.expected]⟩

    example : constitutionalArticle1Paragraph2.quotation =
        fundamentalSystemStatement.quotation ++ partyLeadershipStatement.quotation ++
          fundamentalSystemProhibition.quotation := rfl

    @[legal_model] def constitutionalArticle1Paragraph2Mapping : EnumerationMapping constitutionalArticle1Paragraph2 :=
      { entries := [(constitutionalArticle1Paragraph2.quotation, constitutionalArticle1Paragraph2.expected)] }

    @[legal_model] def article1Paragraph2Validity : LegalModel ProvisionWindow :=
      ⟨constitutionalArticle1Paragraph2.reading, edition2018.validityWindow⟩

    open CnLaw.Semantics.Shared.LegalIdentityRelations
    open CnLaw.Interpretation (Candidate)

    /-- 只固定规范来自哪一国家及行为类型；行为是否实际发生须独立认定。 -/
    @[legal_model] private def isSystemProtectionCase (c : SystemProhibitionCase Instant) : Prop :=
      article1Formalization.retainedWindow.statusAtInstant c.clock c.instant = .inForce ∧
        c.conduct.state = fundamentalSystemProhibition.expected.normState ∧
        c.conduct.action = fundamentalSystemProhibition.expected.action ∧
        c.conduct.target = fundamentalSystemProhibition.expected.systemKind

    @[legal_model] private def personDomain (restricted : Bool) (c : SystemProhibitionCase Instant) : Prop :=
      match c.conduct.actor with
      | .inl _ => False
      | .inr person => ((Article1ActorScope.mk false restricted).conditionAtInstant c.history
          (fun r t => c.sourceValid r.source t) c.instant (.inr person)).establishedP

    @[legal_model] private def organizationDomain (restricted : Bool) (c : SystemProhibitionCase Instant) : Prop :=
      match c.conduct.actor with
      | .inl org => ((Article1ActorScope.mk restricted false).conditionAtInstant c.history
          (fun r t => c.sourceValid r.source t) c.instant (.inl org)).establishedP
      | .inr _ => False

    @[legal_auxiliary "AI：四个主体候选共用法源、审阅状态和判定格式；限缩读法另记录所用解释方法与范围效果"]
    private def actorScopeCandidate (id conclusion note : String) (restricted : Bool)
        (domain : SystemProhibitionCase Instant → Prop) : ConceptReading × Candidate (SystemProhibitionCase Instant) :=
      ⟨{ fundamentalSystemProhibition.reading with
          conclusion := conclusion
          aiFields := [.conclusion, .scopeNote, .methods, .scopeEffect, .assumptions]
          scopeEffect := if restricted then some .restricted else fundamentalSystemProhibition.reading.scopeEffect
          methods := if restricted then [.literal, .systematic] else fundamentalSystemProhibition.reading.methods
          scopeNote := note
          assumptions := ["竞合候选，未由有权解释确认；仅审查变化的这一维度。"] },
        { id := id
          provisionId := "cn_01_001:2018-03-11:1:2"
          methods := [.literal, .systematic]
          basis := {
            kind := .statutoryText
            sourceTitle := "中华人民共和国宪法第1条第2款"
            scopeNote := "此处仅据条文提出竞争读法，不作为有权解释。" }
          status := .unverified
          applies := domain
          holds := fun c => domain c ∧ isSystemProtectionCase c }⟩

    @[legal_model] def allPersonsScope : LegalModel (Candidate (SystemProhibitionCase Instant)) :=
      let c := actorScopeCandidate "art1.2.person.all" "所有个人"
        "不要求中国国籍；也不单凭本款判断个案管辖。" false (personDomain false)
      ⟨c.1, c.2⟩

    @[legal_model] def chineseNationalsScope : LegalModel (Candidate (SystemProhibitionCase Instant)) :=
      let c := actorScopeCandidate "art1.2.person.chinese-nationality" "具有中国国籍的个人"
        "按行为时点核对中国国籍。没有该时点的依据时保留条件，不按无国籍处理；候选未采纳。" true (personDomain true)
      ⟨c.1, c.2⟩

    @[legal_model] def allOrganizationsScope : LegalModel (Candidate (SystemProhibitionCase Instant)) :=
      let c := actorScopeCandidate "art1.2.organization.all" "所有组织"
        "不以在中国注册为主体条件。" false (organizationDomain false)
      ⟨c.1, c.2⟩

    @[legal_model] def chinaRegisteredOrganizationsScope : LegalModel (Candidate (SystemProhibitionCase Instant)) :=
      let c := actorScopeCandidate "art1.2.organization.china-registered" "在中国注册的组织"
        "按行为时点核对在中国的登记。找不到该时点的依据不等于未注册；登记不直接决定管辖权。" true (organizationDomain true)
      ⟨c.1, c.2⟩

    -- AI: A fictional nationality record changes within the same source-valid day.
    -- Evaluating a candidate must not collapse these two instants to that date.
    example :
        let person : PersonId := ⟨"synthetic-review-subject"⟩
        let c : SystemProhibitionCase Bool :=
          ⟨⟨.inr person, PRC.id, .undermine, socialistSystemClass⟩, true, ⟨fun _ => 20180311⟩,
            ⟨[⟨person, PRC.id, true, ⟨id⟩, .recorded systemProhibitionReading.source⟩], []⟩,
            fun _ _ => true⟩
        chineseNationalsScope.expected.applies c ∧
          ¬ chineseNationalsScope.expected.applies { c with instant := false } :=
      ⟨trivial, fun h => h⟩

    @[legal_auxiliary "根本制度属性只读取相应记录和法源效力，不要求整条输入"]
    def fundamentalSystemsAt (facts : Facts Instant OrgId SystemRole PoliticalSystemSet)
        (sourceValid : CnLaw.LawSource.SourceText → Instant → Bool)
        (instant : Instant) : Option PoliticalSystemSet :=
      let field := fundamentalSystemStatement.expected
      ((Facts.readAt facts sourceValid field.state field.role instant).unique?).map (·.value)

    @[legal_auxiliary "首句归类字段指定所查制度集合，后句复用同一字段"]
    def socialistSystemSetAt (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice : Instant → Option FundamentalSystemReadingChoice)
        (instant : Instant) (members : PoliticalSystemSet) : Prop :=
      classification.membersAt knownMembersAt fundamentalSystemStatement.expected.admissibleClass.requiredProperty
        choice (fun _ selected => selected.criterion) instant members

    @[legal_auxiliary "真实时点比较两个独立有据的集合，只将法源窗口按法律日历投影"]
    def fundamentalSentenceAt (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice : Instant → Option FundamentalSystemReadingChoice)
        (facts : Facts Instant OrgId SystemRole PoliticalSystemSet) (instant : Instant) : Prop :=
      sourcedSetEqualityAt (fun t => article1Formalization.retainedWindow.statusAtInstant clock t = .inForce)
        (socialistSystemSetAt classification knownMembersAt choice)
        (fundamentalSystemsAt facts classification.sourceValid) instant

    @[legal_auxiliary "具名的当时制度只有同时满足两项已选归类才构成单元素集合"]
    def chineseSystemMembersAt
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice chineseChoice : Instant → Option FundamentalSystemReadingChoice)
        (systemFacts : Facts Instant OrgId SystemRole PoliticalSystemId)
        (instant : Instant) (members : PoliticalSystemSet) : Prop :=
      ∃ (system : PoliticalSystemId) (socialist chinese : PoliticalSystemSet),
        Facts.uniqueVerifiedValueAt systemFacts classification.sourceValid PRC.id .inUse instant = some system ∧
        socialistSystemSetAt classification knownMembersAt choice instant socialist ∧
        classification.membersAt knownMembersAt .socialismWithChineseCharacteristics chineseChoice
          (fun _ selected => selected.criterion) instant chinese ∧
        socialist system ∧ chinese system ∧ members = (fun candidate => candidate = system)

    @[legal_auxiliary "一般读法直接复用首句；限缩读法还须核实中句在行为时点有效"]
    def Article1ProtectionTarget.setsAtInstant (reading : Article1ProtectionTarget)
        (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice chineseChoice : Instant → Option FundamentalSystemReadingChoice)
        (systemFacts : Facts Instant OrgId SystemRole PoliticalSystemId)
        (instant : Instant) (members : PoliticalSystemSet) : Prop :=
      match reading with
      | .socialistClass => socialistSystemSetAt classification knownMembersAt choice instant members
      | .chineseSystemAtDate =>
          protectionReadingContext.activeOn (clock.legalDay instant) = true ∧
          chineseSystemMembersAt classification knownMembersAt choice chineseChoice systemFacts instant members

    @[legal_auxiliary "在同一时点，若首句明确选定的有据集合是单元素，则根本制度集合也只有该元素"]
    theorem fundamentalSetIsDatedChineseSingleton
        (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice : Instant → Option FundamentalSystemReadingChoice)
        (facts : Facts Instant OrgId SystemRole PoliticalSystemSet)
        (instant : Instant) (system : PoliticalSystemId)
        (sentence : fundamentalSentenceAt clock classification knownMembersAt choice facts instant)
        (members : PoliticalSystemSet)
        (selected : socialistSystemSetAt classification knownMembersAt choice instant members)
        (chineseChoice : Instant → Option FundamentalSystemReadingChoice)
        (systemFacts : Facts Instant OrgId SystemRole PoliticalSystemId)
        (verified : chineseSystemMembersAt classification knownMembersAt choice chineseChoice systemFacts instant members)
        (identity : Facts.uniqueVerifiedValueAt systemFacts classification.sourceValid PRC.id .inUse instant = some system) :
        fundamentalSystemsAt facts classification.sourceValid instant = some (· = system) := by
      obtain ⟨actualSystem, socialist, chinese, recordedSystem, _, _, _, _, singleton⟩ := verified
      cases Option.some.inj (recordedSystem.symm.trans identity)
      obtain ⟨_, left, _, actual, recorded, rfl⟩ := sentence
      have same := classification.membersAt_unique _ _ _ _ _ actual selected
      exact recorded.trans (congrArg some (same.trans singleton))

    @[legal_auxiliary "参考时点的历史读法若覆盖此前有据的制度，则其成员也属于参考时点的根本制度集合"]
    theorem historicalChineseSystemIsFundamental [LT Instant]
        (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice chineseChoice : Instant → Option FundamentalSystemReadingChoice)
        (facts : Facts Instant OrgId SystemRole PoliticalSystemSet)
        (systemFacts : Facts Instant OrgId SystemRole PoliticalSystemId)
        (reference prior : Instant) (historicalScope : Instant → Prop)
        (system : PoliticalSystemId)
        (sentence : fundamentalSentenceAt clock classification knownMembersAt choice facts reference)
        (selected : socialistSystemSetAt classification knownMembersAt choice reference
          (fun candidate => ∃ time members, time < reference ∧ historicalScope time ∧
            chineseSystemMembersAt classification knownMembersAt choice chineseChoice systemFacts time members ∧
            members candidate))
        (earlier : prior < reference) (inScope : historicalScope prior) (members : PoliticalSystemSet)
        (verified : chineseSystemMembersAt classification knownMembersAt choice chineseChoice systemFacts prior members)
        (member : members system) :
        ∃ fundamental, fundamentalSystemsAt facts classification.sourceValid reference = some fundamental ∧ fundamental system := by
      obtain ⟨_, left, right, actual, recorded, equal⟩ := sentence
      have same := classification.membersAt_unique _ _ _ _ _ selected actual
      exact ⟨right, recorded, (same.trans equal) ▸
        ⟨prior, members, earlier, inScope, verified, member⟩⟩

    @[legal_auxiliary "仅组合末句明示的主体、行为、制度范围和沿用法源"]
    def prohibitionSentenceAt
        (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (reading : Article1ProtectionTarget)
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice chineseChoice : Instant → Option FundamentalSystemReadingChoice)
        (systemFacts : Facts Instant OrgId SystemRole PoliticalSystemId)
        (scope : Article1ActorScope) (registration : Instant → OrganizationRegistration)
        (nationality : Instant → Nationality)
        (prohibited : Instant → SystemProhibitionActor → Action → PoliticalSystemId → Prop)
        (instant : Instant) : Prop :=
      scopedProhibitionAt (fun t => article1Formalization.retainedWindow.statusAtInstant clock t = .inForce)
        (reading.setsAtInstant clock classification knownMembersAt choice chineseChoice systemFacts)
        (fun t => scope.eligible (registration t) (nationality t))
        fundamentalSystemProhibition.expected.action prohibited instant

    @[legal_auxiliary "个案复用末句的客体字段，缺少身份事实时保留对应条件"]
    def prohibitionCaseAt
        (clock : CnLaw.TemporalValidity.EditionClock Instant) (reading : Article1ProtectionTarget)
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice chineseChoice : Instant → Option FundamentalSystemReadingChoice)
        (systemFacts : Facts Instant OrgId SystemRole PoliticalSystemId)
        (scope : Article1ActorScope) (history : IdentityHistory Instant CnLaw.LawSource.SourceText)
        (identitySourceValid : CnLaw.LawSource.SourceText → Instant → Bool)
        (instant : Instant) (actor : SystemProhibitionActor) (action : Action) (system : PoliticalSystemId) :
        ConditionalApplicability IdentityRequirement :=
      scopedCaseAt (fun t => article1Formalization.retainedWindow.statusAtInstant clock t = .inForce)
        (reading.setsAtInstant clock classification knownMembersAt choice chineseChoice systemFacts)
        fundamentalSystemProhibition.expected.action (scope.conditionAtInstant history (fun r t => identitySourceValid r.source t))
        instant actor action system

    @[legal_auxiliary "在已核对的沿用窗口内对任意时点量化"]
    def prohibitionThroughout
        (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (reading : Article1ProtectionTarget)
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId)
        (choice chineseChoice : Instant → Option FundamentalSystemReadingChoice)
        (systemFacts : Facts Instant OrgId SystemRole PoliticalSystemId)
        (scope : Article1ActorScope) (registration : Instant → OrganizationRegistration)
        (nationality : Instant → Nationality)
        (prohibited : Instant → SystemProhibitionActor → Action → PoliticalSystemId → Prop) : Prop :=
      holdsDuring article1Formalization.retainedWindow clock
        (prohibitionSentenceAt clock reading classification knownMembersAt choice chineseChoice systemFacts
          scope registration nationality prohibited)

    -- 合成日内记录证明被选解释的事实要求不会退回按日决定。
    example :
        let actor : PersonId := ⟨"synthetic-person"⟩
        let basis := PropertyBasis.recorded systemProhibitionReading.source
        let history : IdentityHistory (Day × Nat) CnLaw.LawSource.SourceText :=
          ⟨[⟨actor, PRC.id, true, ⟨fun t => t.2 == 1⟩, basis⟩,
            ⟨actor, PRC.id, false, ⟨fun t => t.2 == 2⟩, basis⟩], []⟩
        let check := fun hour =>
          (Article1ActorScope.mk false true).conditionAtInstant history (fun _ _ => false) (20180311, hour) (.inr actor)
        check 1 = .established ∧ check 2 = .excluded ∧ check 3 = .requires (.nationality actor PRC.id) :=
      ⟨rfl, rfl, rfl⟩

    example (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (classification : ClassificationEvidence Instant IdeologyId SystemClassification)
        (knownMembersAt : TemporalMemberSet Instant PoliticalSystemId) (choice : Instant → Option FundamentalSystemReadingChoice)
        (instant : Instant) (members : PoliticalSystemSet)
        (selected : socialistSystemSetAt classification knownMembersAt choice instant members) :
        Article1ProtectionTarget.socialistClass.setsAtInstant clock classification knownMembersAt choice
          (fun _ => none) [] instant members ∧
          ¬ fundamentalSentenceAt clock classification knownMembersAt choice [] instant := by
      refine ⟨selected, ?_⟩
      simp [fundamentalSentenceAt, sourcedSetEqualityAt, fundamentalSystemsAt, Facts.readAt, Facts.verifiedAt,
        TemporalProperty.entriesAt, Facts.Result.unique?]

    -- 只在限制主体范围时要求国籍或登记；空的事实记录不足以肯定或否定。
    example (person : PersonId) (org : OrgId) (instant : Instant) :
        let history : IdentityHistory Instant CnLaw.LawSource.SourceText := ⟨[], []⟩
        (Article1ActorScope.mk false true).conditionAtInstant history (fun _ _ => false) instant (.inr person) =
          .requires (.nationality person PRC.id) ∧
        (Article1ActorScope.mk true false).conditionAtInstant history (fun _ _ => false) instant (.inl org) =
          .requires (.organizationRegistration org PRC.id) ∧
        (Article1ActorScope.mk false false).conditionAtInstant history (fun _ _ => false) instant (.inr person) =
          .established := ⟨rfl, rfl, rfl⟩

    example : edition2018.validityWindow.statusAt 20180310 = .notYetInForce := by decide
    example : edition2018.validityWindow.statusAt 20180311 = .inForce := by decide

    /-- AI：事实按查询时点核对；只有按法律日记载的法源及属性生效边界通过时钟换算。 -/
    @[legal_auxiliary "AI：第二句的时点查询复用同一属性记录和已绑定的法源"]
    def leadershipSentenceAt (clock : CnLaw.TemporalValidity.EditionClock Instant)
        (evidenceAt : Instant → ReadingEvidence IdeologyId) (instant : Instant) : Prop :=
      let evidence := evidenceAt instant
      let feature := partyLeadershipStatement.expected.reindex clock.legalDay
      (Facts.verifiedAt [feature]
        (fun source t => sourceInForce evidence.validity (clock.legalDay t) source)
          feature.subject feature.key instant).any (·.value == feature.value) = true

    example :
        let clock : CnLaw.TemporalValidity.EditionClock (Day × Bool) := ⟨Prod.fst⟩
        let evidence := fun (t : Day × Bool) =>
          (⟨fun _ => [], if t.2 then (editionWindowFor? constitutionFamily constitutionEditionWindows) else fun _ => none⟩ : ReadingEvidence IdeologyId)
        leadershipSentenceAt clock evidence (20180311, true) ∧
          ¬ leadershipSentenceAt clock evidence (20180311, false) ∧
          ¬ leadershipSentenceAt clock evidence (20180310, true) := by
      simp only [leadershipSentenceAt]
      decide

    @[legal_auxiliary "末句复核卡显示的范围注释"]
    private def prohibitionScope (hasRestrictiveContext : Bool) : List ReviewScopeFacet := [
      ⟨"主体", "按所选主体解释核对行为时点的组织登记或个人国籍；一般读法不要求这两项。"⟩,
      ⟨"行为", "仅评价「破坏」；是否有具体破坏事实及法律责任须另核。"⟩,
      ⟨"制度范围", if hasRestrictiveContext then
          "一般读法复用款首所选制度集合。限缩候选另需同款新增中句，及行为时点的具体制度和两项所选归类的证据。"
        else "与款首共用同一时点所选制度集合；本版没有登记限缩所需的同版语境。"⟩,
      ⟨"未核条件", "待核登记、国籍或制度证据不是已成立，也不推出许可。"⟩]

  }

-- AI：六个已登记版本均从同一条文声明导出，旧版没有依赖 2018 中句的两项客体对照。
-- AI: The last sentence cites the actual first sentence in every supported edition.
example : article1Formalization.retainedEditions.all (fun edition =>
    match (article1Formalization edition).getLast?, article1FundamentalSystemHistory.ruleAt? edition with
    | some last, some first =>
      match last.fieldUses with
      | [use] =>
        use.reference.citing.provision.edition == first.provision.edition &&
        use.reference.target == first.reading.source &&
        use.reference.field == ``StateSystemAttribute.admissibleClass &&
        !use.readingId.isEmpty &&
        (last.tree.tree.uniqueSlotSpan? use.slot).any (fun (a,b) =>
          String.ofList (last.model.quotation.toList.drop a |>.take (b-a)) == "制度")
      | _ => false
    | _, _ => false) = true := by decide

example : (article1Formalization.retainedEditions.map fun edition =>
    ((article1Formalization edition).flatMap (·.subreadings)).length) = [4, 4, 4, 4, 4, 6] := by decide

-- AI：措辞没改不代表候选解释没改。末句的客体子树在两版均存，
-- 但只在后版将需要同版中句依据的限缩读法列作候选。
#guard match CnLaw.Syntax.Article.compareFragmentAcross? article1Formalization
    `fundamentalSystemProhibitionComponents .amended2004 .amended2018 [0, 2, 1] [0, 2, 1] with
  | none => false
  | some change =>
    change.syntaxChange.sameWording && change.syntaxChange.sameShape &&
      !change.syntaxChange.pathChanged &&
      !(change.priorReadingIds.any (·.startsWith "art1.2.system.chinese-characteristics-at-date")) &&
      (change.nextReadingIds.contains "art1.2.system.chinese-characteristics-at-date")

example : (article1Formalization.retainedEditions.map (fun edition => (article1Formalization edition).length)) =
    [3, 3, 3, 3, 3, 4] := by decide

example :
    let clock : CnLaw.TemporalValidity.EditionClock (Day × Nat) := ⟨Prod.fst⟩
    let firstClauseAt := fun readingAt t =>
      (CnLaw.Syntax.Article.atInstant article1Formalization constitutionFamily constitutionEditionWindows
        article1Formalization.retainedEditions clock readingAt t).filterMap fun entry =>
        if entry.key == `constitutionalStateNatureComponents then some entry.tree else none
    let before := firstClauseAt (fun _ _ => true) (20180310, 23)
    let after := firstClauseAt (fun _ t => t.2 ≥ 12) (20180311, 12)
    before.map (·.reading.source.provision) =
      [(constitutionFamily.source .amended2004 1 "1" "").provision] ∧
    after.map (·.reading.source.provision) =
      [(constitutionFamily.source .amended2018 1 "1" "").provision] ∧
    (firstClauseAt (fun _ t => t.2 ≥ 12) (20180311, 11)).isEmpty = true := by decide

-- AI：六个结构成分直接由树产生；它们的法源取自查询命中的当时版别。
#guard let source := (constitutionFamily.source .amended2004 1 "1" "").provision
  let sentences := CnLaw.Syntax.Article.atInstant article1Formalization constitutionFamily
    constitutionEditionWindows article1Formalization.retainedEditions CnLaw.TemporalValidity.dateClock
    (fun _ _ => true) 20180310
  let nodes := (sentences.filter (·.key == `constitutionalStateNatureComponents)).flatMap
    (fun clause => clause.generatedSyntaxModels Nat)
  nodes.map Prod.fst == [5, 6, 7, 11, 13, 15] &&
    nodes.all (fun (_, node) => node.model.provision == source)

#guard let clock : CnLaw.TemporalValidity.EditionClock (Day × Nat) := ⟨Prod.fst⟩
  let choose := fun (reading : ConceptReading) (instant : Day × Nat) =>
    reading.supporting.isEmpty || instant.2 ≥ 12
  let run := fun t => CnLaw.Syntax.Article.atInstant article1Formalization constitutionFamily
    constitutionEditionWindows article1Formalization.retainedEditions clock choose t
  let count := fun t => ((run t).flatMap (·.subreadings)).length
  [(20180310, 23), (20180311, 11), (20180311, 12)].map count == [4, 5, 6]

/-- 兼容既有以整句为单位的覆盖与 Norm 投影。这里不重复登记词项：
    整句键由经证明逐字等于法源的定序片段导出。 -/
@[legal_model] def constitutionalStateNatureMapping : EnumerationMapping constitutionalStateNature :=
  { entries := [(String.join (constitutionalStateNatureComponents.components.dropLast.map SourceComponent.text),
      constitutionalStateNature.expected)] }

example : constitutionalStateNature.expected.length = 5 ∧
    .normField ``Article1StateNatureAssertion.category ∈ constitutionalStateNature.expected := by decide

-- AI: A changed typed value cannot match under the same field name.
example :
    ``Article1StateNatureAssertion.leadership ∉ stateNatureNormFields.matching (stateNatureStatement Day).expected
      { (stateNatureStatement Day).expected with leadership := (workerPeasantAllianceFor Day, (stateNatureStatement Day).expected.leadership.2) } := by decide
example : constitutionalStateNatureProjection.decode constitutionalStateNature.quotation = none := rfl
example (Instant : Type) : ((stateNatureStatement Instant).expected).foundation.subject = PRC.id ∧
    ((stateNatureStatement Instant).expected).foundation.basis.id = .workerPeasantAlliance ∧
    ((stateNatureStatement Instant).expected).foundation.basis.id ≠ .workerClass := ⟨rfl, rfl, (show CollectiveConcept.workerPeasantAlliance ≠ .workerClass from by decide)⟩

-- 身份证据只影响身份查询，不能凭此填充阶级成员记录。
example (source : CnLaw.LawSource.SourceText) (day : Day) :
    workerStatus.statusAt [⟨⟨"example"⟩, .worker, true, ⟨fun _ => true⟩, .recorded source⟩]
      (fun _ _ => false) ⟨"example"⟩ day = .established ∧
    (workerClassFor Day).membersAt (fun _ _ => true) day = none := ⟨rfl, rfl⟩

-- AI: Synthetic points distinguish membership within one calendar day.
example (source : CnLaw.LawSource.SourceText) :
    let assertion := (stateNatureStatement (Nat × Nat)).expected
    let group : TemporalPersonCollection (Nat × Nat) CollectiveConcept :=
      { assertion.leadership.1 with attributes := [
        ⟨.workerClass, (), fun p => p.key = "example", ⟨fun t => t == (1, 9)⟩, .recorded source⟩,
        ⟨.workerClass, (), fun _ => False, ⟨fun t => t == (1, 10)⟩, .recorded source⟩] }
    group.id = .workerClass ∧
    group.membersAt (fun _ _ => false) (1, 9) = some (fun p => p.key = "example") ∧
    group.membersAt (fun _ _ => false) (1, 10) = some (fun _ => False) := ⟨rfl, rfl, rfl⟩

example :
    (constitutionalStateNatureComponents.components.all fun c => !c.scopeFacets.isEmpty) &&
    (fundamentalSystemComponents.components.all fun c => !c.scopeFacets.isEmpty) &&
    (partyLeadershipComponents.components.all fun c => !c.scopeFacets.isEmpty) &&
    (article1ProhibitionHistory.rules.all fun rule =>
      (fundamentalSystemProhibitionComponents.adaptReview fundamentalSystemProhibitionComponents.components rule.reading.source).all fun c => !c.scopeFacets.isEmpty) := by decide

example : (article1ProhibitionHistory.rules.map fun rule =>
    (fundamentalSystemProhibitionComponents.adaptReview fundamentalSystemProhibitionComponents.components rule.reading.source).countP
      (fun component => match component.value with
        | .alternatives .. | .targetAlternatives .. => true
        | _ => false)) = [2, 2, 2, 2, 2, 3] := by decide

@[legal_model] def socialistFundamentalSystem : LegalModel (List StatePrinciple) :=
  ⟨fundamentalSystemStatement.reading,
    [.socialistFundamentalSystem]⟩

@[legal_model] def socialistFundamentalSystemMapping : EnumerationMapping socialistFundamentalSystem :=
  { entries := [(String.join (fundamentalSystemComponents.components.dropLast.map SourceComponent.text),
    socialistFundamentalSystem.expected)] }

@[norm_projection] def socialistFundamentalSystemProjection : EnumerationProjection socialistFundamentalSystem :=
  { relation := .composition,actor := "社会主义制度",prerequisites := []
    decode := fun text => socialistFundamentalSystemMapping.decode ("社会主义制度" ++ text) }

@[legal_model] def communistPartyIdentity : LegalModel OrgId :=
  ⟨partyLeadershipStatement.reading, cpcOrgId⟩

@[legal_model, legal_organization] def communistPartyNames : IdentityNames communistPartyIdentity :=
  ⟨["中国共产党"], by decide, by decide, by decide, false, []⟩

@[legal_model] def partyLeadershipPrinciple : LegalModel (List StatePrinciple) :=
  ⟨partyLeadershipStatement.reading,
    [.partyLeadershipCharacteristic partyLeadershipStatement.expected.value.1]⟩

@[legal_model] def partyLeadershipPrincipleMapping : EnumerationMapping partyLeadershipPrinciple :=
  { entries := [(String.join (partyLeadershipComponents.components.dropLast.map SourceComponent.text),
    partyLeadershipPrinciple.expected)] }

@[legal_model, legal_organization_use] def partyLeadershipPrincipleRefs :
    OrganizationReferences partyLeadershipPrincipleMapping :=
  ⟨fun principle => match principle with
    | .partyLeadershipCharacteristic id => some (.organization id)
    | _ => none⟩

@[norm_projection] def partyLeadershipPrincipleProjection : EnumerationProjection partyLeadershipPrinciple :=
  { relation := .composition,actor := "中国共产党领导",prerequisites := []
    decode := fun text => partyLeadershipPrincipleMapping.decode ("中国共产党领导" ++ text) }

@[legal_model] def fundamentalSystemSubjects : LegalModel (List FundamentalSystemSubject) :=
  ⟨fundamentalSystemProhibition.reading,
    fundamentalSystemProhibitionComponents.components.filterMap fun component =>
      match component.value with
      | .alternatives (.subjectClass subject) .. => some subject
      | _ => none⟩

@[legal_model] def fundamentalSystemSubjectsMapping : EnumerationMapping fundamentalSystemSubjects :=
  { entries := [(String.join (fundamentalSystemProhibitionComponents.components.dropLast.map SourceComponent.text),
    fundamentalSystemSubjects.expected)] }

@[norm_projection] def fundamentalSystemSubjectsProjection : EnumerationProjection fundamentalSystemSubjects :=
  { relation := .prohibition,focus := .subject "禁止破坏社会主义制度",prerequisites := [],auditModelOmissions := true
    decode := fun text => fundamentalSystemSubjectsMapping.decode ("禁止" ++ text ++ "破坏社会主义制度") }

/-! ### 第1条第2款：同一制度的根本地位、领导特征与禁止破坏 -/

example : socialistFundamentalSystemProjection.decode "是中华人民共和国的制度" = none := by decide
example : partyLeadershipPrincipleProjection.decode "是中国特色社会主义的特征" = none := by decide
example : fundamentalSystemSubjectsProjection.decode "任何组织" = none := by decide

@[legal_model] def popularSovereigntyPrinciple : LegalModel (List StatePrinciple) :=
  ⟨{ source := constitutionFamily.source .amended2018 2 "1" "中华人民共和国的一切权力属于人民。"
     methods := [.literal],conclusion := "中华人民共和国的一切权力属于人民。"
     scopeNote := "权力来源原则，并未列举直接行权方式。" },[.allPowerToPeople]⟩

@[legal_model] def popularSovereigntyMapping : EnumerationMapping popularSovereigntyPrinciple :=
  { entries := [("中华人民共和国的一切权力属于人民",[.allPowerToPeople])] }

@[norm_projection] def popularSovereigntyProjection : EnumerationProjection popularSovereigntyPrinciple :=
  { relation := .purpose,actor := "中华人民共和国",prerequisites := []
    decode := fun text => popularSovereigntyMapping.decode ("中华人民共和国的" ++ text) }

@[norm_projection] def statePowerOrganRefsProjection : EnumerationProjection statePowerOrganRefsBinding :=
  { relation := .authority,focus := .subject "行使国家权力",prerequisites := [],auditModelOmissions := true
    decode := decodeCoveredClauses "和" statePowerOrganRefsMapping.decode }

/-- 第2条第二款在同一权力来源下分别明确全国人大和地方各级人大。 -/
@[legal_model] def statePowerExercise : LegalModel (List (OrgRef × Action)) :=
  ⟨statePowerOrganRefsBinding.reading,statePowerOrganRefs.map (fun ref => (ref,.exerciseAuthority))⟩

@[legal_model] def statePowerExerciseMapping : EnumerationMapping statePowerExercise :=
  { entries := [("人民行使国家权力的机关是全国人民代表大会和地方各级人民代表大会",
      [(.organization npcOrgId,.exerciseAuthority),(.organizationType localCongressType,.exerciseAuthority)])]
    termsPresent := by simp }

@[legal_model, legal_organization_use] def statePowerExerciseRefs : OrganizationReferences statePowerExerciseMapping :=
  ⟨fun (ref,_) => some ref⟩

@[norm_projection] def statePowerExerciseProjection : EnumerationProjection statePowerExercise :=
  { relation := .authority,focus := .subject "行使国家权力",prerequisites := [],auditModelOmissions := true
    decode := fun text => do
      let actors ← statePowerOrganRefsProjection.decode text
      return actors.map (fun ref => (ref,.exerciseAuthority)) }

@[legal_model, legal_non_action] inductive PublicManagementMatter where
  | stateAffairs | economyCulture | socialAffairs
  deriving DecidableEq

/-- 第2条第三款的管理须依法律规定，通过各种法定途径和形式。
不能从权力属于人民的原则直接推定某个事实上的管理行为已获授权。 -/
@[legal_model] def publicManagementPermitted (_ : PublicManagementMatter) (legalBasis : FactStatus) := legalBasis

@[legal_model] def publicManagementPermittedBinding : LegalModel (PublicManagementMatter → FactStatus → FactStatus) :=
  ⟨{ source := constitutionFamily.source .amended2018 2 "3" "人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务。"
     methods := [.literal],conclusion := "人民通过依法规定的各种途径和形式管理国家、经济文化和社会事务。"
     scopeNote := "本款不闭合具体途径；实际适用法律和程序另核。"
     externalFacts := ["具体法律依据、行为和适用程序。"] },publicManagementPermitted⟩

@[legal_model] def publicManagementMatters : LegalModel (List (Action × PublicManagementMatter)) :=
  ⟨publicManagementPermittedBinding.reading,[(.manage,.stateAffairs),(.manage,.economyCulture),(.manage,.socialAffairs)]⟩

@[legal_model] def publicManagementMattersMapping : EnumerationMapping publicManagementMatters :=
  { entries := [("人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务",
    [(.manage,.stateAffairs),(.manage,.economyCulture),(.manage,.socialAffairs)])]
    termsPresent := by simp }

@[norm_projection] def publicManagementMattersProjection : EnumerationProjection publicManagementMatters :=
  { relation := .right,actor := "人民",prerequisites := ["依照法律规定"],auditModelOmissions := true
    decode := fun text => publicManagementMattersMapping.decode ("人民" ++ text) }

@[legal_model] def democraticCentralismPrinciple : LegalModel (List StatePrinciple) :=
  ⟨{ source := constitutionFamily.source .amended2018 3 "1" "中华人民共和国的国家机构实行民主集中制的原则。"
     methods := [.literal],conclusion := "国家机构实行民主集中制原则。"
     scopeNote := "原则本身不推出具体表决或机构授权程序。" },[.democraticCentralism]⟩

@[legal_model] def democraticCentralismMapping : EnumerationMapping democraticCentralismPrinciple :=
  { entries := [("中华人民共和国的国家机构实行民主集中制的原则",[.democraticCentralism])] }

@[norm_projection] def democraticCentralismProjection : EnumerationProjection democraticCentralismPrinciple :=
  { relation := .purpose,actor := "中华人民共和国的国家机构",prerequisites := []
    decode := fun text => democraticCentralismMapping.decode ("中华人民共和国的国家机构" ++ text) }

@[legal_model, legal_non_action] inductive RepresentativeOrganRelation where
  | democraticallyElected | accountableToPeople | supervisedByPeople
  | formedByCongress | accountableToCongress | supervisedByCongress
  deriving DecidableEq

@[legal_model] def representativeOrganRelations : LegalModel (List RepresentativeOrganRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 3 "2" "全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督。"
     methods := [.literal],conclusion := "各级人大由民主选举产生，并对人民负责、受人民监督。"
     scopeNote := "产生、负责和监督是三种关系；具体选举程序及监督方式另依法核验。" },
    [.democraticallyElected,.accountableToPeople,.supervisedByPeople]⟩

@[legal_model] def representativeOrganRelationsMapping : EnumerationMapping representativeOrganRelations :=
  { entries := [("全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督",
    [.democraticallyElected,.accountableToPeople,.supervisedByPeople])] }

@[norm_projection] def representativeOrganRelationsProjection : EnumerationProjection representativeOrganRelations :=
  { relation := .procedure,actor := "全国人民代表大会和地方各级人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := fun text => representativeOrganRelationsMapping.decode ("全国人民代表大会和地方各级人民代表大会都" ++ text) }

@[legal_model] def representativeOrganActors : LegalModel (List OrgRef) :=
  ⟨representativeOrganRelations.reading,statePowerOrganRefs⟩

@[legal_model] def representativeOrganActorsMapping : EnumerationMapping representativeOrganActors :=
  { entries := [("全国人民代表大会",[.organization npcOrgId]),("地方各级人民代表大会",[.organizationType localCongressType])] }

@[norm_projection] def representativeOrganActorsProjection : EnumerationProjection representativeOrganActors :=
  { relation := .procedure,focus := .subject "由民主选举产生，对人民负责，受人民监督",prerequisites := []
    decode := decodeCoveredClauses "和" representativeOrganActorsMapping.decode }

@[norm_projection] def congressAccountableClassesProjection : EnumerationProjection congressAccountableClassesBinding :=
  { relation := .procedure,focus := .subject "都由人民代表大会产生，对它负责，受它监督"
    prerequisites := [],decode := decodeCoveredClauses "、" congressAccountableClassesMapping.decode,auditModelOmissions := true }

@[legal_model] def congressAccountabilityRelations : LegalModel (List RepresentativeOrganRelation) :=
  ⟨congressAccountableClassesBinding.reading,[.formedByCongress,.accountableToCongress,.supervisedByCongress]⟩

@[legal_model] def congressAccountabilityRelationsMapping : EnumerationMapping congressAccountabilityRelations :=
  { entries := [("都由人民代表大会产生，对它负责，受它监督",[.formedByCongress,.accountableToCongress,.supervisedByCongress])] }

@[norm_projection] def congressAccountabilityRelationsProjection : EnumerationProjection congressAccountabilityRelations :=
  { relation := .procedure,actor := "国家行政机关、监察机关、审判机关、检察机关",prerequisites := []
    decode := congressAccountabilityRelationsMapping.decode,auditModelOmissions := true }

/-- 统一领导和地方的主动性、积极性同时构成职权划分原则，
本款没有给出某个机关的具体权限清单。 -/
@[legal_model] def centralLocalDivisionPrinciples : LegalModel (List StatePrinciple) :=
  ⟨{ source := constitutionFamily.source .amended2018 3 "4" "中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则。"
     methods := [.literal],conclusion := "在中央统一领导下发挥地方主动性、积极性。"
     scopeNote := "划分原则不自动推出特定机关的权限；各项权限另依法源。" },
    [.centralUnifiedLeadership,.localInitiative,.localEnthusiasm]⟩

@[legal_model] def centralLocalDivisionPrinciplesMapping : EnumerationMapping centralLocalDivisionPrinciples :=
  { entries := [("中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则",
    [.centralUnifiedLeadership,.localInitiative,.localEnthusiasm])]
    termsPresent := by simp }

@[norm_projection] def centralLocalDivisionPrinciplesProjection : EnumerationProjection centralLocalDivisionPrinciples :=
  { relation := .purpose,actor := "中央和地方的国家机构",prerequisites := []
    decode := fun text => do
      let clause ← text.dropPrefix? "职权的划分"
      centralLocalDivisionPrinciplesMapping.decode ("中央和地方的国家机构职权的划分，" ++ clause.toString) }

/-! ## 第29条：武装力量归属、宪法任务与国家建设职责
下列只表示宪法的抽象组织性质和任务类别，不推断任何现实行动、
部署、命令、执法权或具体机关的合法授权。 -/
@[legal_model, legal_non_action] inductive ArmedForcesPurpose where
  | belongsToPeople | consolidateDefense | resistAggression | protectCountry
  | protectPeacefulLabor | nationalConstruction | servePeople
  deriving DecidableEq

@[legal_model] def armedForcesPurposes : LegalModel (List ArmedForcesPurpose) :=
  ⟨{ source := armedForcesIdentity.reading.source
     methods := [.literal],conclusion := "武装力量归属人民并承担六项明示宪法任务。"
     scopeNote := "只表示条文明示任务类别，不把任务当作现实军事行动或具体权限。" },
    [.belongsToPeople,.consolidateDefense,.resistAggression,.protectCountry,.protectPeacefulLabor,.nationalConstruction,.servePeople]⟩

@[legal_model] def armedForcesPurposesMapping : EnumerationMapping armedForcesPurposes :=
  { entries := [("中华人民共和国的武装力量属于人民",[.belongsToPeople]),
      ("它的任务是巩固国防",[.consolidateDefense]),("抵抗侵略",[.resistAggression]),
      ("保卫祖国",[.protectCountry]),("保卫人民的和平劳动",[.protectPeacefulLabor]),
      ("参加国家建设事业",[.nationalConstruction]),("努力为人民服务",[.servePeople])] }

@[norm_projection] def armedForcesPurposesProjection : EnumerationProjection armedForcesPurposes :=
  { relation := .purpose,actor := "中华人民共和国的武装力量",prerequisites := [],auditModelOmissions := true
    decode := fun text => do
      let [ownership,tasks] := text.splitOn "。" | none
      let owner ← armedForcesPurposesMapping.decode ("中华人民共和国的武装力量" ++ ownership)
      let list ← decodeCoveredClauses "，" armedForcesPurposesMapping.decode tasks
      return owner ++ list }

@[legal_model, legal_non_action] inductive DefenseConstructionGoal where
  | revolutionary | modern | regular | strengthenedDefense
  deriving DecidableEq

@[legal_model] def defenseConstructionGoals : LegalModel (List DefenseConstructionGoal) :=
  ⟨{ source := constitutionFamily.source .amended2018 29 "2" "国家加强武装力量的革命化、现代化、正规化的建设，增强国防力量。"
     methods := [.literal],conclusion := "国家加强武装力量三方面建设，增强国防力量。"
     scopeNote := "宪法建设职责的抽象范围，不预设具体手段或现实现状。" },
    [.revolutionary,.modern,.regular,.strengthenedDefense]⟩

@[legal_model] def defenseConstructionGoalsMapping : EnumerationMapping defenseConstructionGoals :=
  { entries := [("国家加强武装力量的革命化、现代化、正规化的建设，增强国防力量",
    [.revolutionary,.modern,.regular,.strengthenedDefense])] }

@[norm_projection] def defenseConstructionGoalsProjection : EnumerationProjection defenseConstructionGoals :=
  { relation := .duty,actor := "国家",prerequisites := [],auditModelOmissions := true
    decode := fun text => defenseConstructionGoalsMapping.decode ("国家" ++ text) }

example : publicManagementPermitted .stateAffairs .undetermined = .undetermined := rfl

attribute [deprecated "Use the shared temporal organization CnLaw.Semantics.Shared.PoliticalOrganizations.CPC; use CPC.id only where an identity key is required." (since := "2026-12-16")]
  communistPartyId

attribute [deprecated "Legacy Norm list. Read the relevant temporal organization property instead." (since := "2026-12-16")]
  StatePrinciple constitutionalStateNature socialistFundamentalSystem partyLeadershipPrinciple

end CnLaw.Semantics.Constitution.StateInstitutions
