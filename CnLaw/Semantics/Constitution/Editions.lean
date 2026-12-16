import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.EditionRegistry

namespace CnLaw.Semantics.Constitution


edition_catalog Edition for "cn_01_001" titled "中华人民共和国宪法"
  successive constitutionFamily legacy_windows constitutionEditionWindows since "2026-12-17" where
  | enacted1954 => "1954-09-20" text "constitution-history/edition-1954.txt"
  | enacted1975 => "1975-01-17" text "constitution-history/edition-1975.txt"
  | enacted1978 => "1978-03-05" text "constitution-history/edition-1978.txt"
  | amended1979 => "1979-07-01" text "constitution-history/amendment-1979.txt"
  | amended1980 => "1980-09-10" text "constitution-history/amendment-1980.txt"
  | enacted1982 => "1982-12-04" text "constitution-history/edition-1982.txt"
      legacy_year commences 19821204 announced_at "https://www.gov.cn/gongbao/shuju/1982/gwyb198220.pdf#page=3"
  | amended1988 => "1988-04-12" text "constitution-history/amendment-1988.txt"
      legacy_year commences 19880412 announced_at "https://www.hzrd.gov.cn/wsxflszlclg/xx/zhrmghgxf/lcxfxza/index.html"
  | amended1993 => "1993-03-29" text "constitution-history/amendment-1993.txt"
      legacy_year commences 19930329 announced_at "https://www.hzrd.gov.cn/wsxflszlclg/xx/zhrmghgxf/lcxfxza/index.html"
  | amended1999 => "1999-03-15" text "constitution-history/amendment-1999.txt"
      legacy_year commences 19990315 announced_at "https://wb.flk.npc.gov.cn/xffl/PDF/1e02bf5f3d6f49079a8692e1f1cab72f.pdf#page=1"
  | amended2004 => "2004-03-14" text "constitution-history/edition-2004.txt"
      legacy_year commences 20040314 pin_for_use edition2004
  | amended2018 => "2018-03-11" text "constitution-history/edition-2018.txt"
      legacy_year commences 20180311 pin_for_use edition2018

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
