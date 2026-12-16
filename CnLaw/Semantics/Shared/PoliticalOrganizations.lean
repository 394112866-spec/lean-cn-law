import CnLaw.Kernel.TemporalOrganization
import CnLaw.Kernel.LegalModel.Attributes

namespace CnLaw.Semantics.Shared.PoliticalOrganizations
open CnLaw.Organization

@[legal_model] def cpcOrgId : OrgId := ⟨"cn-cpc"⟩

@[legal_auxiliary "中国共产党的统一组织身份；组织类别和时点事实另以法源绑定"]
def CPC : TemporalOrganization := ⟨cpcOrgId⟩

end CnLaw.Semantics.Shared.PoliticalOrganizations
