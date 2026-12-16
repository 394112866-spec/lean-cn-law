import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.EditionRegistry

/-!
# 宪法版本的统一身份

本文件复用 Kernel 的版本和文本地址结构，仅提供本法版本身份与已经固定的文本见证。
列出四次独立制宪及其修正后的版别，身份存在不代表已经取得独立整合正文或已完成模型。
目前法律模型实际使用1982年原始文本及1993、2004、2018年修正文本。
各专题可通过限定版本集合接收经过该模型核对的版本；身份可统一比较，不因共同使用类型自动扩大适用范围。
-/
namespace CnLaw.Semantics.Constitution

edition_keys Edition for "cn_01_001" deprecated_aliases "2026-12-16" where
  | enacted1954 => "1954-09-20"
  | enacted1975 => "1975-01-17"
  | enacted1978 => "1978-03-05"
  | amended1979 => "1979-07-01"
  | amended1980 => "1980-09-10"
  | enacted1982 => "1982-12-04" legacy_year
  | amended1988 => "1988-04-12" legacy_year
  | amended1993 => "1993-03-29" legacy_year
  | amended1999 => "1999-03-15" legacy_year
  | amended2004 => "2004-03-14" legacy_year
  | amended2018 => "2018-03-11" legacy_year

/-! ## 已固定的修正前后正文（监察机关沿革核验所用）

正文摘要来自 corpus/constitution-history/sources.json，并以实际文本字节校验。
路径只是本历史文本集合的文本身份，不宣称旧版已经进入全国 Norm 登记。
-/

/-- 2004年修正文本至2018年修正案生效前。 -/
@[legal_auxiliary "固定历史正文的版本元数据；有效期供统一版本内核选择"]
def edition2004 : CnLaw.Edition.Version :=
  ⟨"cn_01_001", "constitution-history/edition-2004.txt",
   "d8deb870558057f3b9297a917a195ff300879a8eda713cbe5787798afbe87385",
   20040314, some (20180311, .superseded)⟩

/-- 2018年修正文本；当前历史记录未给出终止日期。 -/
@[legal_auxiliary "固定历史正文的版本元数据，不代替版本适用审查"]
def edition2018 : CnLaw.Edition.Version :=
  ⟨"cn_01_001", "constitution-history/edition-2018.txt",
   "68431ae41b965d0f9c2c06588f0933873c91c6b7e8de1987f865a63485804cdb",
   20180311, none⟩

/-- 只有施行证据而无独立固定整合正文的版别。固定正文的版本窗口由内核直接读取。 -/
@[legal_auxiliary "固定施行公告的出处；不假定重建文本是独立固定正文"]
def constitutionEditionWindows : List (CnLaw.Edition.WindowEvidence Edition) :=
  [⟨.enacted1982, ⟨.corpus "constitution-history/edition-1982.txt", 19821204,
       some (19880412, .superseded)⟩, "https://www.gov.cn/gongbao/shuju/1982/gwyb198220.pdf#page=3"⟩,
   ⟨.amended1988, ⟨.corpus "constitution-history/amendment-1988.txt", 19880412,
       some (19930329, .superseded)⟩, "https://www.hzrd.gov.cn/wsxflszlclg/xx/zhrmghgxf/lcxfxza/index.html"⟩,
   ⟨.amended1993, ⟨.corpus "constitution-history/amendment-1993.txt", 19930329,
       some (19990315, .superseded)⟩, "https://www.hzrd.gov.cn/wsxflszlclg/xx/zhrmghgxf/lcxfxza/index.html"⟩,
   ⟨.amended1999, ⟨.corpus "constitution-history/amendment-1999.txt", 19990315,
       some (edition2004.firstDay, .superseded)⟩, "https://wb.flk.npc.gov.cn/xffl/PDF/1e02bf5f3d6f49079a8692e1f1cab72f.pdf#page=1"⟩]

/-- 本法唯一版别身份关联。四次独立制宪及七次修正的日期键
取自 corpus/constitution-history 中已固定正文或修正案的通过日期。
登记身份并不推定存在独立整合后的全篇正文，更不将通过日一律视为施行日。
完整正文与效力窗口的联合见证仍由下方独立证据决定。 -/
@[legal_edition_family]
def constitutionFamily : CnLaw.Edition.Family Edition :=
  let law := "cn_01_001"
  let oldRef : CnLaw.Edition.Reference := ⟨law, Edition.amended2004.value⟩
  let newRef : CnLaw.Edition.Reference := ⟨law, Edition.amended2018.value⟩
  { instrument := law
    registered := CnLaw.Edition.Family.namedRows law "中华人民共和国宪法"
      Edition.registeredKeys
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide
    pinnedVersions := [(.amended2004, ⟨oldRef, edition2004⟩), (.amended2018, ⟨newRef, edition2018⟩)] }

/-- AI：条文从本法命名空间读取版本登记、效力证据和既有历史命名。 -/
@[legal_auxiliary "本法唯一版别登记的条文书写入口，不另登记版别或效力证据"]
def articleEditionDefaults : CnLaw.Edition.ArticleDefaults Edition :=
  ⟨constitutionFamily, constitutionEditionWindows, Edition.legacyReviewSuffixes⟩

-- 法名来自已核对的宪法文本；同名的2004年、2018年文本仍是不同版本。
example : constitutionFamily.namedReference? .amended2018 =
    some ⟨⟨"cn_01_001", "2018-03-11"⟩, "中华人民共和国宪法"⟩ := by decide
example : CnLaw.Edition.resolveNamed constitutionFamily.namedReferences "中华人民共和国宪法" none = none := rfl
example : CnLaw.Edition.resolveNamed constitutionFamily.namedReferences "中华人民共和国宪法"
    (some "2004-03-14") = some ⟨"cn_01_001", "2004-03-14"⟩ := by decide

-- AI: An unregistered key does not create an edition, even with a plausible date.
example : constitutionFamily.reference? ⟨"2018-03-12"⟩ = none := by decide
example : constitutionFamily.reference? .enacted1954 =
    some ⟨"cn_01_001", "1954-09-20"⟩ := by decide
example : constitutionFamily.reference? .amended1980 =
    some ⟨"cn_01_001", "1980-09-10"⟩ := by decide
example : constitutionFamily.pinnedText .enacted1954 = none := rfl
example : constitutionFamily.pinnedText .enacted1982 = none := rfl
example : constitutionFamily.pinnedText .amended1993 = none := rfl

end CnLaw.Semantics.Constitution
