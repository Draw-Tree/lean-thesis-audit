/-
  ThesisAudit.Core

  報告用的資料結構，以及把審查結果輸出成 Markdown 的函式。

  設計重點：`Evidence.proved` 這個建構子必須同時收到一個命題和它的證明。
  所以報告內每一項標示為「Lean 已證明」的內容，都一定通過了 Lean 核心的檢查，
  不可能只是文字聲稱。未能形式化的部分必須用 `Evidence.notFormalizable` 如實標示。

  報告的寫法以「完全沒有接觸過 Lean 的讀者也能看懂」為準：
  每項發現先用一句話說完，再用日常語言解釋，再用一個小數字例子示範，
  技術細節放在最後並摺疊起來。
-/

namespace ThesisAudit

/-- 缺口類別。 -/
inductive GapKind where
  /-- 結論需要一個文章沒有寫出的前提才成立。 -/
  | hiddenPremise
  /-- 所舉的證據同時符合相反的解釋，推不出結論。 -/
  | nonSequitur
  /-- 結論取決於一個文章沒有給出的數字。 -/
  | hiddenParameter
  /-- 結論只在某個條件持續成立時才成立，而該條件本身未經論證。 -/
  | conditional
  /-- 沒有公開推導，無法重算或轉成命題。 -/
  | unverifiable
  deriving DecidableEq, Repr

def GapKind.label : GapKind → String
  | .hiddenPremise => "欠了一個沒有說出口的前提"
  | .nonSequitur => "證據不足以支持結論"
  | .hiddenParameter => "欠了一個關鍵數字"
  | .conditional => "只在特定條件下才成立"
  | .unverifiable => "只有答案，沒有算式"

/-- 對原文結論的影響有多大。屬編者判斷。 -/
inductive Severity where
  | high
  | medium
  | low
  deriving DecidableEq, Repr

def Severity.label : Severity → String
  | .high => "大"
  | .medium => "中"
  | .low => "小"

/-- 一項證據：要麼是 Lean 已檢查的定理，要麼如實說明為何未能形式化。 -/
inductive Evidence where
  | proved (statement : Prop) (proof : statement) (theoremName : String) (plain : String)
  | notFormalizable (reason : String)

/-- `proved_by 定理名 "白話說明"`：引用一條已證明的定理作為證據，並自動記下定理名稱。 -/
macro "proved_by " n:ident plain:str : term =>
  `(Evidence.proved _ $n $(Lean.Syntax.mkStrLit (toString n.getId)) $plain)

def Evidence.render : Evidence → String
  | .proved _ _ name plain => s!"- ✅ 已證明：{plain}（定理 `{name}`）"
  | .notFormalizable reason => s!"- ⚠️ 未能檢查：{reason}"

/-- 一項發現。欄位的次序就是報告內的閱讀次序。 -/
structure Finding where
  id : String
  kind : GapKind
  severity : Severity
  /-- 白話標題。 -/
  title : String
  /-- 一句話說完整項發現。 -/
  oneLine : String
  /-- 文章怎樣說（轉述）。 -/
  articleSays : String
  /-- 問題在哪裏：用日常語言寫，每個元素是一段。 -/
  problem : List String
  /-- 用數字看一次：Markdown 行，可以包含表格。沒有例子時留空。 -/
  worked : List String
  /-- 要補上甚麼，這一步才說得通。 -/
  missing : String
  /-- 讀者可以留意的數據（可轉成 Draw Tree 的葉節點條件）。 -/
  watch : String
  /-- 形式化時採用的簡化假設。 -/
  model : String
  evidence : List Evidence

structure Source where
  label : String
  url : String

/-- 對一篇研究的審查。 -/
structure Audit where
  slug : String
  title : String
  author : String
  /-- 文章的形式，例如「季度股東信」「社交平台帖文」「長篇文章」。篇幅不同的文章，分數不宜直接比較。 -/
  format : String
  published : String
  sources : List Source
  /-- 文章在說甚麼（白話摘要）。 -/
  thesis : String
  /-- 文章寫出來的事實。 -/
  premises : List String
  /-- 文章要讀者接受的判斷。 -/
  conclusions : List String
  findings : List Finding
  /-- 覆算後成立的部分：文章的數字或推論，經 Lean 重算後與原文一致。不影響評分，但應該如實列出。 -/
  verified : List Evidence := []
  /-- 本次沒有檢查的部分。 -/
  notChecked : List String
  leanFile : String

/-! ## 評分

評分規則刻意寫得簡單，任何人都可以用紙筆重算：

- 五個評分項目與五種缺口一一對應，每項滿分 20 分，合計 100 分。
- 每項發現按「對結論的影響」在所屬項目扣分：大扣 12 分，中扣 7 分，小扣 3 分。
- 每個項目最低 0 分。

分數量度的是「文章寫出來的推論有多完整」，不是結論的對錯，也不是投資表現。
哪些地方算作發現、影響屬大中小，都是編者判斷；分數只是把這些判斷按固定規則加總。
-/

def GapKind.all : List GapKind :=
  [.hiddenPremise, .nonSequitur, .hiddenParameter, .conditional, .unverifiable]

/-- 評分項目的名稱（正面寫法）。 -/
def GapKind.dimension : GapKind → String
  | .hiddenPremise => "前提有否寫齊"
  | .nonSequitur => "證據能否支持結論"
  | .hiddenParameter => "關鍵數字是否齊全"
  | .conditional => "成立條件有否說明"
  | .unverifiable => "算式是否公開"

/-- 排行榜欄位用的簡稱。 -/
def GapKind.short : GapKind → String
  | .hiddenPremise => "前提"
  | .nonSequitur => "證據"
  | .hiddenParameter => "數字"
  | .conditional => "條件"
  | .unverifiable => "算式"

def dimensionMax : Nat := 20

def Severity.penalty : Severity → Nat
  | .high => 12
  | .medium => 7
  | .low => 3

/-- 把發現簡化成（類別，影響）一對，評分只用到這兩項。 -/
def Audit.marks (a : Audit) : List (GapKind × Severity) :=
  a.findings.map fun f => (f.kind, f.severity)

def deductionOf (marks : List (GapKind × Severity)) (k : GapKind) : Nat :=
  match marks with
  | [] => 0
  | (k', s) :: rest => (if k' = k then s.penalty else 0) + deductionOf rest k

/-- 某個項目的得分。自然數減法不會低於 0，所以每項最低 0 分。 -/
def Audit.dimensionScore (a : Audit) (k : GapKind) : Nat :=
  dimensionMax - deductionOf a.marks k

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- 總分，滿分 100。 -/
def Audit.score (a : Audit) : Nat :=
  sumNat (GapKind.all.map a.dimensionScore)

/-- 分數對應的文字描述。 -/
def gradeLabel (score : Nat) : String :=
  if score ≥ 85 then "推論大致完整"
  else if score ≥ 70 then "有幾處需要補充"
  else if score ≥ 50 then "關鍵步驟需要補充"
  else "主要結論未能由所寫前提推出"

/-- 由高分至低分排列；同分時保持登記次序。 -/
def ranked (audits : List Audit) : List Audit :=
  audits.mergeSort fun a b => decide (a.score ≥ b.score)

/-- 名次：分數比它高的文章數目加一，所以同分同名次。 -/
def rankOf (audits : List Audit) (a : Audit) : Nat :=
  (audits.filter fun b => decide (b.score > a.score)).length + 1

/-! ## 輸出 Markdown -/

def joinLines (xs : List String) : String :=
  "\n".intercalate xs

def numberedFrom : Nat → List String → List String
  | _, [] => []
  | i, x :: rest => s!"{i}. {x}" :: numberedFrom (i + 1) rest

def numbered (xs : List String) : List String :=
  numberedFrom 1 xs

def bullets (xs : List String) : List String :=
  xs.map fun x => "- " ++ x

/-- 每段之後加一行空行。 -/
def paragraphs : List String → List String
  | [] => []
  | p :: rest => p :: "" :: paragraphs rest

/-- 有內容才輸出的小節。 -/
def block (heading : String) (body : List String) : List String :=
  if body.isEmpty then [] else [s!"**{heading}**", ""] ++ body ++ [""]

def Finding.render (f : Finding) : String :=
  joinLines (
    [ s!"#### {f.id}　{f.title}",
      "",
      s!"> **一句話**：{f.oneLine}",
      "",
      s!"類別：{f.kind.label}｜對結論的影響：{f.severity.label}",
      "",
      "**文章怎樣說**",
      "",
      f.articleSays,
      "",
      "**問題在哪裏**",
      "" ]
    ++ paragraphs f.problem
    ++ block "用數字看一次" f.worked
    ++ [ "**要補上甚麼，這一步才說得通**",
         "",
         f.missing,
         "",
         "**讀者可以留意的數據**",
         "",
         f.watch,
         "",
         "<details>",
         "<summary>Lean 檢查了甚麼（技術細節，可以略過）</summary>",
         "",
         s!"簡化假設：{f.model}",
         "" ]
    ++ f.evidence.map Evidence.render
    ++ [ "", "</details>" ])

/-- 某個項目的扣分原因，例如「BUR-1（影響大，扣 12 分）」。 -/
def Audit.deductionNotes (a : Audit) (k : GapKind) : String :=
  let hits := a.findings.filter fun f => decide (f.kind = k)
  if hits.isEmpty then "沒有發現"
  else "；".intercalate (hits.map fun f =>
    s!"{f.id}（影響{f.severity.label}，扣 {f.severity.penalty} 分）")

def Audit.scoreTable (a : Audit) : List String :=
  [ "| 評分項目 | 得分 | 扣分原因 |",
    "|---|---|---|" ]
  ++ GapKind.all.map (fun k =>
      s!"| {k.dimension} | {a.dimensionScore k} / {dimensionMax} | {a.deductionNotes k} |")
  ++ [ s!"| **合計** | **{a.score} / 100** | {gradeLabel a.score} |" ]

def Audit.render (a : Audit) : String :=
  joinLines (
    [ s!"## {a.title}",
      "",
      s!"- 作者：{a.author}",
      s!"- 形式：{a.format}",
      s!"- 發表時間：{a.published}",
      "- 來源：" ]
    ++ a.sources.map (fun s => s!"  - [{s.label}]({s.url})")
    ++ [ "",
         "### 文章在說甚麼",
         "",
         a.thesis,
         "",
         "文章寫出來的事實（前提）：",
         "" ]
    ++ numbered a.premises
    ++ [ "", "文章要讀者接受的判斷（結論）：", "" ]
    ++ numbered a.conclusions
    ++ [ "", "### 評分", "" ]
    ++ a.scoreTable
    ++ [ "", "### 發現", "" ]
    ++ [ "\n\n".intercalate (a.findings.map Finding.render) ]
    ++ (if a.verified.isEmpty then [] else
          [ "", "### 覆算後成立的部分", "",
            "以下是文章內經重新計算後與原文一致的數字或推論。列出來是為了公平：檢查不只找缺口，站得住的地方也應該說明。", "" ]
          ++ a.verified.map Evidence.render)
    ++ [ "", "### 這次沒有檢查的部分", "" ]
    ++ bullets a.notChecked
    ++ [ "", s!"Lean 原始碼：`{a.leanFile}`", "" ])

def summaryRows (a : Audit) : List String :=
  a.findings.map fun f => s!"| {f.id} | {a.title} | {f.oneLine} |"

def concatLists : List (List String) → List String
  | [] => []
  | xs :: rest => xs ++ concatLists rest

/-! ## 排行榜 -/

def leaderboardRow (audits : List Audit) (a : Audit) : String :=
  let cells := GapKind.all.map fun k => toString (a.dimensionScore k)
  s!"| {rankOf audits a} | {a.title} | {a.format} | **{a.score}** | "
    ++ " | ".intercalate cells
    ++ s!" | {a.findings.length} | {gradeLabel a.score} |"

def leaderboardTable (audits : List Audit) : List String :=
  [ "| 名次 | 研究 | 形式 | 總分 | "
      ++ " | ".intercalate (GapKind.all.map GapKind.short)
      ++ " | 發現數目 | 評語 |",
    "|---|---|---|---|---|---|---|---|---|---|---|" ]
  ++ (ranked audits).map (leaderboardRow audits)

def scoringNotes : List String :=
  [ "**分數怎樣計**",
    "",
    "- 五個評分項目，每項滿分 20 分，合計 100 分：" ++
      "、".intercalate (GapKind.all.map GapKind.dimension) ++ "。",
    s!"- 每項發現在所屬項目扣分：影響大扣 {Severity.high.penalty} 分，" ++
      s!"影響中扣 {Severity.medium.penalty} 分，影響小扣 {Severity.low.penalty} 分。每個項目最低 0 分。",
    "- 加總由程式執行，規則寫在 `ThesisAudit/Core.lean`，每篇文章的總分另有定理鎖定（`ThesisAudit/Registry.lean`）。",
    "",
    "**分數代表甚麼，不代表甚麼**",
    "",
    "- 分數量度的是「文章寫出來的推論有多完整」。分數高，表示讀者不用自己補假設，也能由文章的事實走到結論。",
    "- 分數**不代表**結論的對錯，也不代表作者的投資表現。推論完整的文章可以看錯，推論有缺口的文章也可以看對。",
    "- 哪些地方算作發現、影響屬大中小，是編者判斷；分數只是把這些判斷按固定規則加總。不同意某項判斷的讀者，可以修改後重新編譯，分數會隨之改變。",
    "- 文章的形式不同，分數不宜直接比較：幾百字的帖文沒有篇幅交代所有假設，長篇文章涉及的推論步驟也更多。每篇只檢查主要論證，沒有逐句檢查。",
    "- 只檢查公開部分。付費內容沒有閱讀，作者可能已在其中補上這些地方。",
    "- 本排行榜只供研究方法參考，不構成投資建議。" ]

def renderLeaderboard (audits : List Audit) : String :=
  joinLines (
    [ "# 推論完整度排行榜",
      "",
      "> 本檔案由 `lake exe report leaderboard` 產生，請勿手動修改。",
      "",
      "每篇公開研究按同一套規則評分。分數只回答一個問題：" ++
        "**只看文章寫出來的事實，能不能走到它的結論？**",
      "" ]
    ++ leaderboardTable audits
    ++ [ "" ]
    ++ scoringNotes
    ++ [ "", "每項發現的詳細說明見 [REPORT.md](REPORT.md)。", "" ])

def renderReport (audits : List Audit) : String :=
  joinLines (
    [ "# 投資研究論證審查報告",
      "",
      "> 本報告由 `lake exe report` 產生，請勿手動修改。",
      "",
      "## 這份報告在做甚麼",
      "",
      "研究文章通常這樣寫：先列出幾個事實，然後說「所以……」。" ++
        "這份報告只檢查一件事：**「所以」這一步，是否真的能由前面的事實推出來。**",
      "",
      "做法分三步：",
      "",
      "1. 把文章寫出來的事實逐條列出，稱為「前提」；把文章要讀者接受的判斷也列出，稱為「結論」。",
      "2. 把前提和結論改寫成數學句子，交給 Lean 檢查。" ++
        "Lean 是一個檢查證明的程式：它不懂股票，也沒有立場，只回答一個問題：只憑這幾個前提，能不能推出這個結論？",
      "3. 推不出的時候，找出還欠甚麼。可能是一句沒有說出口的假設，也可能是一個沒有給出的數字。這就是報告所說的「缺口」。",
      "",
      "舉一個生活例子。有人說：「這家餐廳天天排長隊，所以它一定很賺錢。」" ++
        "排長隊是事實，但由排隊推到賺錢，中間欠了一句「每位客人帶來的收入高過成本」。" ++
        "如果餐廳正在賠本促銷，隊伍再長也不賺錢。" ++
        "指出這一點，並不是說餐廳不賺錢，而是說：要相信這個結論，還要多查一個數字。",
      "",
      "本報告對每篇文章做的，就是同一件事。",
      "",
      "## 排行榜",
      "",
      "分數只回答一個問題：只看文章寫出來的事實，能不能走到它的結論？",
      "" ]
    ++ leaderboardTable audits
    ++ [ "" ]
    ++ scoringNotes
    ++ [ "",
      "## 怎樣讀每一項發現",
      "",
      "每項發現按同一個次序寫：",
      "",
      "- **一句話**：整項發現的重點。",
      "- **文章怎樣說**：用我們自己的文字轉述原文。",
      "- **問題在哪裏**：用日常語言解釋推論欠了甚麼。",
      "- **用數字看一次**：一個小例子，表內的數字都經 Lean 檢查。",
      "- **要補上甚麼**：補了這一項，推論才完整。",
      "- **讀者可以留意的數據**：日後哪些公開數據可以回答這個問題。",
      "- **Lean 檢查了甚麼**：技術細節，預設摺疊，不看也不影響理解。",
      "",
      "請留意：",
      "",
      "- 「發現」指論證中需要補上的地方，不代表作者的結論是錯的，更不構成對任何人的指控。",
      "- 只檢查文章公開的部分。付費內容沒有閱讀，作者可能已在其中補上這些地方。",
      "- 例子經過簡化，所用假設列在每項發現的技術細節內。",
      "- 「對結論的影響」是編者的判斷。本報告只供研究方法參考，不構成投資建議。",
      "",
      "## 總覽",
      "",
      "| 編號 | 研究 | 一句話 |",
      "|---|---|---|" ]
    ++ concatLists ((ranked audits).map summaryRows)
    ++ [ "" ]
    ++ [ "\n".intercalate ((ranked audits).map Audit.render) ])

/-! ## 輸出 JSON

供網站等其他程式讀取排行榜。內容與 Markdown 排行榜來自同一份資料。
-/

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    acc ++ (match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\t' => "\\t"
      | c => c.toString)) ""

def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

def jsonObj (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => jsonStr k ++ ": " ++ v) ++ "}"

def jsonArr (items : List String) : String :=
  "[" ++ ", ".intercalate items ++ "]"

def GapKind.key : GapKind → String
  | .hiddenPremise => "hidden_premise"
  | .nonSequitur => "non_sequitur"
  | .hiddenParameter => "hidden_parameter"
  | .conditional => "conditional"
  | .unverifiable => "unverifiable"

def Severity.key : Severity → String
  | .high => "high"
  | .medium => "medium"
  | .low => "low"

def Finding.toJson (f : Finding) : String :=
  jsonObj [
    ("id", jsonStr f.id),
    ("kind", jsonStr f.kind.key),
    ("kind_label", jsonStr f.kind.label),
    ("severity", jsonStr f.severity.key),
    ("penalty", toString f.severity.penalty),
    ("title", jsonStr f.title),
    ("one_line", jsonStr f.oneLine),
    ("missing", jsonStr f.missing),
    ("watch", jsonStr f.watch) ]

def Audit.toJson (audits : List Audit) (a : Audit) : String :=
  jsonObj [
    ("rank", toString (rankOf audits a)),
    ("slug", jsonStr a.slug),
    ("title", jsonStr a.title),
    ("author", jsonStr a.author),
    ("format", jsonStr a.format),
    ("published", jsonStr a.published),
    ("score", toString a.score),
    ("grade", jsonStr (gradeLabel a.score)),
    ("dimensions", jsonArr (GapKind.all.map fun k => jsonObj [
      ("key", jsonStr k.key),
      ("label", jsonStr k.dimension),
      ("score", toString (a.dimensionScore k)),
      ("max", toString dimensionMax) ])),
    ("findings", jsonArr (a.findings.map Finding.toJson)),
    ("verified_count", toString a.verified.length),
    ("sources", jsonArr (a.sources.map fun s => jsonObj [("label", jsonStr s.label), ("url", jsonStr s.url)])),
    ("lean_file", jsonStr a.leanFile) ]

def renderJson (audits : List Audit) : String :=
  jsonObj [
    ("schema", jsonStr "lean-thesis-audit/leaderboard/v1"),
    ("scoring", jsonObj [
      ("dimension_max", toString dimensionMax),
      ("penalty_high", toString Severity.high.penalty),
      ("penalty_medium", toString Severity.medium.penalty),
      ("penalty_low", toString Severity.low.penalty) ]),
    ("audits", "[\n  " ++ ",\n  ".intercalate ((ranked audits).map (Audit.toJson audits)) ++ "\n]") ]

end ThesisAudit
