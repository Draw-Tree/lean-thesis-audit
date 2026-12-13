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
  published : String
  sources : List Source
  /-- 文章在說甚麼（白話摘要）。 -/
  thesis : String
  /-- 文章寫出來的事實。 -/
  premises : List String
  /-- 文章要讀者接受的判斷。 -/
  conclusions : List String
  findings : List Finding
  /-- 本次沒有檢查的部分。 -/
  notChecked : List String
  leanFile : String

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

def Audit.render (a : Audit) : String :=
  joinLines (
    [ s!"## {a.title}",
      "",
      s!"- 作者：{a.author}",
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
    ++ [ "", "### 發現", "" ]
    ++ [ "\n\n".intercalate (a.findings.map Finding.render) ]
    ++ [ "", "### 這次沒有檢查的部分", "" ]
    ++ bullets a.notChecked
    ++ [ "", s!"Lean 原始碼：`{a.leanFile}`", "" ])

def summaryRows (a : Audit) : List String :=
  a.findings.map fun f => s!"| {f.id} | {a.title} | {f.oneLine} |"

def concatLists : List (List String) → List String
  | [] => []
  | xs :: rest => xs ++ concatLists rest

def renderReport (audits : List Audit) : String :=
  joinLines (
    [ "# 股票研究論證審查報告",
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
    ++ concatLists (audits.map summaryRows)
    ++ [ "" ]
    ++ [ "\n".intercalate (audits.map Audit.render) ])

end ThesisAudit
