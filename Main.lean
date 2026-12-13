import ThesisAudit

/-- `lake exe report`：把所有審查輸出成 Markdown 報告。 -/
def main : IO Unit :=
  IO.println (ThesisAudit.renderReport ThesisAudit.all)
