import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.EditionRegistry

namespace CnLaw.Semantics.Constitution

editions constitutionFamily : Edition for "cn_01_001" titled "中华人民共和国宪法" where
  | enacted1954 => "1954-09-20"
  | enacted1975 => "1975-01-17"
  | enacted1978 => "1978-03-05"
  | amended1979 => "1979-07-01"
  | amended1980 => "1980-09-10"
  | enacted1982 => "1982-12-04" 19821204
  | amended1988 => "1988-04-12" 19880412
  | amended1993 => "1993-03-29" 19930329
  | amended1999 => "1999-03-15" 19990315
  | amended2004 => "2004-03-14" 20040314
  | amended2018 => "2018-03-11" 20180311

end CnLaw.Semantics.Constitution
