/-
  所有審查的登記表。新增一篇審查後，把它加到 `all` 內，報告就會包含它。
-/
import ThesisAudit.Audits.BurryDepreciation
import ThesisAudit.Audits.PershingICE

namespace ThesisAudit

def all : List Audit := [
  Audits.BurryDepreciation.audit,
  Audits.PershingICE.audit
]

end ThesisAudit
