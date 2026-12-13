/-
  所有審查的登記表。新增一篇審查後，把它加到 `all` 內，報告就會包含它。
-/
import ThesisAudit.Audits.BurryDepreciation
import ThesisAudit.Audits.PershingICE
import ThesisAudit.Audits.KerrisdaleMSTR
import ThesisAudit.Audits.SequoiaAIRevenue
import ThesisAudit.Audits.PershingUber
import ThesisAudit.Audits.SituationalAwareness
import ThesisAudit.Audits.SALetter5

namespace ThesisAudit

def all : List Audit := [
  Audits.BurryDepreciation.audit,
  Audits.PershingICE.audit,
  Audits.KerrisdaleMSTR.audit,
  Audits.SequoiaAIRevenue.audit,
  Audits.PershingUber.audit,
  Audits.SituationalAwareness.audit,
  Audits.SALetter5.audit
]

/-! ## 分數鎖定

每篇文章的總分在這裏寫成定理。日後有人修改某項發現的類別或影響程度，
分數就會改變，這裏的定理隨即不成立，必須一併更新，改動因此不會無聲無息地發生。
-/

theorem score_burry_depreciation : Audits.BurryDepreciation.audit.score = 62 := by decide
theorem score_pershing_ice : Audits.PershingICE.audit.score = 90 := by decide
theorem score_kerrisdale_mstr : Audits.KerrisdaleMSTR.audit.score = 86 := by decide
theorem score_sequoia_ai_600b : Audits.SequoiaAIRevenue.audit.score = 78 := by decide
theorem score_pershing_uber : Audits.PershingUber.audit.score = 90 := by decide
theorem score_situational_awareness : Audits.SituationalAwareness.audit.score = 71 := by decide
theorem score_sa_letter_5 : Audits.SALetter5.audit.score = 67 := by decide

end ThesisAudit
