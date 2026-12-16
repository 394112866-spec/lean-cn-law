import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.EditionRegistry

namespace CnLaw.Semantics.Constitution

/-! AI：一版一行。版别日期、固定文本和经核实的施行日分别登记。
未写施行日不推定效力；修正案原件不当作整合全文。连续替代只适用于有施行证据的六版。
原始采集地址与选区见 corpus/constitution-history/sources.json。 -/
edition_catalog Edition for "cn_01_001" titled "中华人民共和国宪法"
  successive constitutionFamily legacy_windows constitutionEditionWindows since "2026-12-17" where
  | enacted1954 => "1954-09-20" text "constitution-history/edition-1954.txt"
      sha256 "45f86dad31082c00c12cac0cfac7415bd3ac2d09e074a7df8088fbb172aac35f"
  | enacted1975 => "1975-01-17" text "constitution-history/edition-1975.txt"
      sha256 "cc0c5bedb00ba1919b32f8db82db0eca81e5cf99f223c5e8742d1abb1d0715b7"
  | enacted1978 => "1978-03-05" text "constitution-history/edition-1978.txt"
      sha256 "a1d1a87e5eb7bc035324d9aa9939a4e3f6a58bb3f0eee127a7f8d778f0001072"
  | amended1979 => "1979-07-01" text "constitution-history/amendment-1979.txt"
      sha256 "9e7cf3dab2a423b129e940c4975ec579178544a775cae9a89fdd582f3c3d21c5"
  | amended1980 => "1980-09-10" text "constitution-history/amendment-1980.txt"
      sha256 "9c42cbf1a05bb95b085f66e4e240120069a96a00d1c2b2bbcb8a219d7986d844"
  | enacted1982 => "1982-12-04" text "constitution-history/edition-1982.txt"
      sha256 "475f0b97618c0cb1e9e3ba19de3558117ef042fc69dbe01cb62b8e9745a069d3"
      legacy_year commences 19821204 announced_at "https://www.gov.cn/gongbao/shuju/1982/gwyb198220.pdf#page=3"
  | amended1988 => "1988-04-12" text "constitution-history/amendment-1988.txt"
      sha256 "2784af6f83419d5ee8c0256b7db2c190c98d181301885e39b9792da8aeb64343"
      legacy_year commences 19880412 announced_at "https://www.hzrd.gov.cn/wsxflszlclg/xx/zhrmghgxf/lcxfxza/index.html"
  | amended1993 => "1993-03-29" text "constitution-history/amendment-1993.txt"
      sha256 "071245f6fce7a7bdca105a3e9799b669d9558c934fd30043381d50952f0ca18e"
      legacy_year commences 19930329 announced_at "https://www.hzrd.gov.cn/wsxflszlclg/xx/zhrmghgxf/lcxfxza/index.html"
  | amended1999 => "1999-03-15" text "constitution-history/amendment-1999.txt"
      sha256 "f9c2d3208bbeee13ea5da97d96c7c48ee0d078a8da176a41356ac1e5e5cec427"
      legacy_year commences 19990315 announced_at "https://wb.flk.npc.gov.cn/xffl/PDF/1e02bf5f3d6f49079a8692e1f1cab72f.pdf#page=1"
  | amended2004 => "2004-03-14" text "constitution-history/edition-2004.txt"
      sha256 "d8deb870558057f3b9297a917a195ff300879a8eda713cbe5787798afbe87385"
      legacy_year commences 20040314 pin_for_use edition2004
  | amended2018 => "2018-03-11" text "constitution-history/edition-2018.txt"
      sha256 "68431ae41b965d0f9c2c06588f0933873c91c6b7e8de1987f865a63485804cdb"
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
