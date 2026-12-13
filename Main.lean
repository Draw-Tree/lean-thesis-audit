import ThesisAudit

/-- `lake exe report`：把所有審查輸出成 Markdown 報告。
    `lake exe report leaderboard`：只輸出排行榜。
    `lake exe report json`：以 JSON 輸出排行榜和各項發現的摘要，供其他程式讀取。 -/
def main (args : List String) : IO Unit :=
  match args with
  | ["leaderboard"] => IO.println (ThesisAudit.renderLeaderboard ThesisAudit.all)
  | ["json"] => IO.println (ThesisAudit.renderJson ThesisAudit.all)
  | _ => IO.println (ThesisAudit.renderReport ThesisAudit.all)
