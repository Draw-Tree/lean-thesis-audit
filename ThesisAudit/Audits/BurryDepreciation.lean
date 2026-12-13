/-
  審查對象：Michael Burry 關於大型雲端公司折舊年期的論點
  （2025-11-10 公開帖文，以及 2026-07 Substack 文章的公開部分）。

  本檔只處理公開可見的內容；付費部分沒有閱讀。原文一律轉述，不作引錄。
-/
import ThesisAudit.Core
import ThesisAudit.Finance

namespace ThesisAudit.Audits.BurryDepreciation

open ThesisAudit ThesisAudit.Finance

/-! ## BUR-1　換代週期 ⇒ 折舊被低估？ -/

/-- 一個「世界」：只記錄與這個論證有關的三個量。 -/
structure World where
  /-- 晶片換代週期（年）。 -/
  cycle : Nat
  /-- 帳面折舊年期（年）。 -/
  bookLife : Nat
  /-- 資產每年帶來的收入（任意單位），由第 1 年起。 -/
  rents : List Nat

/-- 文章明示的前提：換代週期 2 至 3 年；帳面年期為 5 至 6 年。 -/
abbrev StatedPremises (w : World) : Prop :=
  2 ≤ w.cycle ∧ w.cycle ≤ 3 ∧ 5 ≤ w.bookLife ∧ w.bookLife ≤ 6

/-- 結論：首年帳面折舊低於經濟折舊。

    經濟折舊按每年收入佔全期收入的比例分攤成本，首年份額為 `r₁ / Σr`；
    直線折舊首年份額為 `1 / L`。`r₁ / Σr > 1 / L` 等價於 `r₁ · L > Σr`。 -/
abbrev Understated (w : World) : Prop :=
  sumList w.rents < w.rents.headD 0 * w.bookLife

/-- 情境甲：兩年換代一次，但舊設備六年內收入持平。 -/
def flatWorld : World := ⟨2, 6, [10, 10, 10, 10, 10, 10]⟩

/-- 情境乙：兩年換代一次，舊設備收入每年減半。 -/
def decayWorld : World := ⟨2, 6, [32, 16, 8, 4, 2, 1]⟩

/-- 兩個情境都符合文章明示的前提，但結論一個不成立、一個成立。
    所以明示的前提不足以決定結論。 -/
theorem stated_premises_do_not_decide :
    (StatedPremises flatWorld ∧ ¬ Understated flatWorld) ∧
    (StatedPremises decayWorld ∧ Understated decayWorld) := by
  decide

theorem sumList_replicate (c r : Nat) : sumList (List.replicate c r) = c * r := by
  induction c with
  | zero => simp [sumList]
  | succ c ih => rw [List.replicate_succ, sumList, ih, Nat.succ_mul, Nat.add_comm]

/-- 補上的前提：資產只在一個換代週期內有收入（每年 `r`），之後歸零。
    只要帳面年期長過換代週期，結論就成立。 -/
theorem bridge_premise_suffices (c L r : Nat) (hc : 1 ≤ c) (hr : 0 < r) (hL : c < L) :
    Understated ⟨c, L, List.replicate c r⟩ := by
  show sumList (List.replicate c r) < (List.replicate c r).headD 0 * L
  rw [sumList_replicate]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  rw [List.replicate_succ, List.headD_cons, Nat.mul_comm r L]
  exact Nat.mul_lt_mul_of_pos_right hL hr

/-! ## BUR-2　少計的折舊是時間差 -/

/-- 資本開支每年持平。 -/
def constCapex : Nat → Nat := fun _ => 600

/-- 資本開支連續三年倍增（600、1200、2400），之後停止。 -/
def rampStop : Nat → Nat := fun s => if s < 3 then 600 * 2 ^ s else 0

/-- 資本開支連續三年倍增，之後維持在 2400。 -/
def rampFlat : Nat → Nat := fun s => if s < 3 then 600 * 2 ^ s else 2400

/-- 開支持平時，進入穩定狀態後 3 年期與 6 年期的年度折舊完全相同。 -/
theorem steady_state_no_gap :
    ∀ t, t < 16 → 5 ≤ t → fleetDep constCapex 3 t = fleetDep constCapex 6 t := by
  decide

/-- 開支倍增期間（及其後兩年），6 年期的年度折舊低於 3 年期。 -/
theorem ramp_understates :
    ∀ t, t < 5 → fleetDep rampStop 6 t < fleetDep rampStop 3 t := by
  decide

/-- 開支停止後，方向逆轉：6 年期的年度折舊高於 3 年期。 -/
theorem ramp_stop_reverses :
    ∀ t, t < 8 → 5 ≤ t → fleetDep rampStop 3 t < fleetDep rampStop 6 t := by
  decide

/-- 整段期間合計，兩個年期的累計折舊相同。 -/
theorem ramp_stop_cumulative_equal :
    cumFleetDep rampStop 3 8 = 4200 ∧ cumFleetDep rampStop 6 8 = 4200 := by
  decide

/-- 開支由倍增轉為持平後，年度折舊差距在一個帳面年期內歸零。 -/
theorem ramp_flat_converges :
    ∀ t, t < 16 → 7 ≤ t → fleetDep rampFlat 3 t = fleetDep rampFlat 6 t := by
  decide

/-- 報告內表格的數字：資本開支倍增三年後停止，第 1 至 8 年的年度折舊（3 年期，6 年期）。 -/
theorem ramp_stop_table :
    (List.range 8).map (fun t => (fleetDep rampStop 3 t, fleetDep rampStop 6 t)) =
      [(200, 100), (600, 300), (1400, 700), (1200, 700), (800, 700), (0, 700), (0, 600), (0, 400)] := by
  decide

/-! ## BUR-3　兩家公司反方向調整 -/

/-- 以月計：Amazon 由 72 個月降至 60 個月，Meta 升至 66 個月。
    兩家公司的年期差距由 12 個月縮窄至 6 個月。 -/
theorem estimates_converged : absDiff 60 66 < absDiff 72 60 := by
  decide

/-- 存在一個真實年期（64 個月），令兩次調整都減少了誤差。
    只要 Meta 調整前的年期不超過 61 個月，這個結果都成立。 -/
theorem opposite_revisions_can_both_improve :
    ∀ m₀, m₀ < 62 →
      absDiff 60 64 < absDiff 72 64 ∧ absDiff 66 64 < absDiff m₀ 64 := by
  decide

/-- 報告內表格的數字：真實年期為 64 個月時，兩家公司調整前後與實際的差距。 -/
theorem revision_error_table :
    absDiff 72 64 = 8 ∧ absDiff 60 64 = 4 ∧ absDiff 66 64 = 2 := by
  decide

/-! ## 審查記錄 -/

def audit : Audit where
  slug := "burry-depreciation"
  title := "Michael Burry：雲端公司的折舊年期"
  author := "Michael Burry（Cassandra Unchained）"
  format := "社交平台帖文及網誌文章"
  published := "2025-11-10 公開帖文；2026-07-09 Substack 文章（只計公開部分）"
  leanFile := "ThesisAudit/Audits/BurryDepreciation.lean"
  sources := [
    ⟨"Cassandra Unchained〈Short Thoughts July 8, 2026〉（公開部分）",
      "https://michaeljburry.substack.com/p/short-thoughts-july-8-2026-nvda-neos"⟩,
    ⟨"CNBC 2025-11-25 報道（Nvidia 回應及 Burry 的答覆）",
      "https://www.cnbc.com/2025/11/25/nvidia-pushes-back-on-charges-that-ai-investment-is-a-bubble.html"⟩,
    ⟨"Luminix 整理的論點時間線（含 2025-11-10 帖文內容）",
      "https://www.useluminix.com/reports/market-research/michael-burry-ai-thesis"⟩,
    ⟨"edgarstat：Meta 與 Amazon 2025 年報內的伺服器年期變動",
      "https://edgarstat.com/blog/server-useful-lives-and-operating-margins-at-meta-and-amazon"⟩
  ]
  thesis :=
    "公司買機器的錢不會一次過記入成本，而是分若干年攤分，每年攤分的金額稱為折舊。" ++
    "分得愈多年，每年的成本愈少，帳面盈利愈高。" ++
    "文章認為：大型雲端公司把伺服器分五至六年攤分，但 Nvidia 的晶片兩三年就換一代，" ++
    "所以這些公司每年記的折舊太少，盈利被高估。"
  premises := [
    "Nvidia 晶片及伺服器的產品週期為 2 至 3 年。",
    "大型雲端公司正大幅增加資本開支，主要用於購買這類設備。",
    "這些公司同時把運算設備的估計可用年期延長。",
    "2025 年 1 月 1 日起，Amazon 把部分伺服器及網絡設備的年期由 6 年縮短至 5 年；" ++
      "Meta 把大部分伺服器及網絡資產的年期延長至 5.5 年。"
  ]
  conclusions := [
    "延長年期令折舊被低估，盈利被人為推高。",
    "2026 至 2028 年合共少記折舊約 1,760 億美元；到 2028 年，Oracle 盈利高估 26.9%，Meta 高估 20.8%。",
    "兩家公司同時向相反方向調整，說明折舊年期不是對事實的量度，而是調節盈利的工具。"
  ]
  findings := [
    { id := "BUR-1"
      kind := .hiddenPremise
      severity := .high
      title := "新產品出得快，不等於舊機器不值錢"
      oneLine :=
        "文章由「晶片兩三年換一代」直接推到「機器只值兩三年」，中間欠了一步：舊機器之後還能賺多少錢。"
      articleSays :=
        "Nvidia 的晶片每兩至三年換一代，雲端公司卻把機器分五至六年攤分成本，" ++
        "所以每年記入帳的折舊太少，盈利看起來比實際多。"
      problem := [
        "「多久出一款新產品」和「舊產品還能用多久」是兩回事。" ++
          "手機每年都有新型號，但去年的手機今年仍然可以用，也可以轉售。",
        "舊機器應該分幾年攤分，要看它在往後幾年還能帶來多少收入。" ++
          "如果新一代推出之後，舊機器的租金大跌，文章的結論就成立；" ++
          "如果舊機器仍然租得出去、租金跌得不多，分五六年攤分就不算少記。" ++
          "決定答案的是舊機器的租金走勢，而這個數字文章沒有提供。",
        "作者其後補充，他的意思不是舊機器租不出去，而是成本應該在機器仍屬最先進的那段時間內收回。" ++
          "這是一個可以討論的主張，但它是作者對「折舊應該怎樣算」的定義，不是由換代週期推出來的結果。"
      ]
      worked := [
        "假設一部機器分 6 年攤分，晶片同樣是 2 年換一代。比較兩個情境：",
        "",
        "| | 第 1 至 6 年的租金收入 | 第 1 年收入佔全期 | 分 6 年攤分，第 1 年佔 | 第 1 年的折舊是否記少了 |",
        "|---|---|---|---|---|",
        "| 情境甲：舊機器租金不跌 | 10、10、10、10、10、10 | 六分之一 | 六分之一 | 沒有 |",
        "| 情境乙：租金每年減半 | 32、16、8、4、2、1 | 約一半 | 六分之一 | 記少了 |",
        "",
        "兩個情境的換代週期完全一樣，結論卻相反。"
      ]
      missing :=
        "一個關於舊機器收入的前提，例如「新一代推出後，舊機器的租金會大幅下跌」，並且要有數據支持。"
      watch :=
        "舊一代 GPU 續租時的價格比首份合約跌了多少；二手成交價比原價跌了多少。" ++
        "文章本身提到一名租賃商的說法：一批舊型號以原價的 95% 續租。" ++
        "這個數字如果屬實而且有代表性，情況會比較接近「舊機器租金不跌」的情境，折舊就沒有記少。"
      model :=
        "機器每年應該攤分的成本，按該年收入佔全期收入的比例計算；帳面折舊每年攤分相同金額，期末不留殘值。"
      evidence := [
        proved_by stated_premises_do_not_decide
          "情境甲和情境乙都符合文章寫出來的事實，但一個沒有少記折舊，一個有。",
        proved_by bridge_premise_suffices
          "補上「機器只在一個換代週期內有收入」這個前提之後，只要攤分年期長過換代週期，就一定少記。"
      ] }
  , { id := "BUR-2"
      kind := .conditional
      severity := .high
      title := "少記的折舊不會消失，只是推後；要一直少記，就要一直買更多"
      oneLine :=
        "折舊無論分多少年攤分，總數都一樣。文章說到 2028 年盈利仍被高估，其實同時假設了資本開支到 2028 年仍在增加。"
      articleSays :=
        "把年期拉長，令 2026 至 2028 年合共少記約 1,760 億美元折舊，到 2028 年盈利被高估兩成以上。"
      problem := [
        "先看一部機器。成本 600，分 3 年攤分是每年 200，分 6 年攤分是每年 100。" ++
          "分 6 年的做法，頭 3 年每年少記 100；但到了第 4 至 6 年，分 3 年的一方已經攤完，" ++
          "分 6 年的一方仍要每年記 100。六年合計，兩種做法都是 600。少記的部分沒有消失，只是推後了。",
        "所以，要令少記的情況一年接一年持續下去，只有一個辦法：每年買的機器比上一年多，" ++
          "令新機器少記的金額蓋過舊機器補記的金額。" ++
          "一旦買機器的金額不再增加，差距就會消失；一旦金額減少，分 6 年的一方每年記的折舊反而較多。",
        "這不代表文章的數字是錯的。它代表「2028 年盈利被高估」這個結論背後，" ++
          "還有一個沒有寫明的條件：資本開支到 2028 年仍在增加。",
        "作者另一個主要看法，是這一輪資本開支過度、遲早回落。" ++
          "兩個看法放在一起，對開支走勢的要求並不相同（這一句是編者的判斷）。"
      ]
      worked := [
        "假設一家公司連續三年買機器，金額每年加倍（600、1,200、2,400），之後不再買。每年記入帳的折舊如下：",
        "",
        "| | 第 1 年 | 第 2 年 | 第 3 年 | 第 4 年 | 第 5 年 | 第 6 年 | 第 7 年 | 第 8 年 | 合計 |",
        "|---|---|---|---|---|---|---|---|---|---|",
        "| 分 3 年攤分 | 200 | 600 | 1,400 | 1,200 | 800 | 0 | 0 | 0 | 4,200 |",
        "| 分 6 年攤分 | 100 | 300 | 700 | 700 | 700 | 700 | 600 | 400 | 4,200 |",
        "| 分 6 年的一方少記了 | 100 | 300 | 700 | 500 | 100 | −700 | −600 | −400 | 0 |",
        "",
        "頭五年分 6 年的一方少記，後三年多記，八年合計完全相同。"
      ]
      missing :=
        "各公司 2026 至 2028 年的資本開支走勢。文章要說明的不只是年期太長，還要說明開支會一直增加到 2028 年。"
      watch :=
        "各公司每季公布的資本開支指引；年報內伺服器及網絡設備的折舊金額；有沒有為舊設備提早減值。"
      model :=
        "每年攤分相同金額，期末不留殘值，不計減值；機器在購入當年開始攤分。" ++
        "表內是示意用的數字，不是任何公司的實際數據。"
      evidence := [
        proved_by total_depreciation_invariant
          "任何成本、任何兩個年期，攤分完畢之後的累計折舊都相同。",
        proved_by ramp_stop_table
          "上表每一格的數字。",
        proved_by ramp_understates
          "開支加倍期間及其後兩年，分 6 年的一方每年記的折舊較少。",
        proved_by ramp_stop_reverses
          "停止買機器之後，分 6 年的一方每年記的折舊較多。",
        proved_by ramp_stop_cumulative_equal
          "八年合計，兩種做法的累計折舊都是 4,200。",
        proved_by steady_state_no_gap
          "如果每年買機器的金額不變，兩種做法每年記的折舊完全相同。",
        proved_by ramp_flat_converges
          "如果開支由加倍轉為不變，兩種做法的差距會歸零。"
      ] }
  , { id := "BUR-3"
      kind := .nonSequitur
      severity := .medium
      title := "兩家公司一加一減，不代表數字是隨意定的"
      oneLine :=
        "一家把年期縮短、一家把年期拉長，文章視為「年期只是調節盈利的工具」的證據；" ++
        "但兩個估計向中間靠攏時，同樣會出現一加一減。"
      articleSays :=
        "2025 年初，Amazon 把部分伺服器的年期由 6 年減至 5 年，Meta 同時把年期加到 5.5 年。" ++
        "同樣的硬件，兩家公司卻向相反方向調整，可見年期不是在量度甚麼事實，只是調節盈利的工具。"
      problem := [
        "設想兩個人估計同一袋米的重量。甲原本估 6 公斤，後來改為 5 公斤；乙原本估 5 公斤，後來改為 5.5 公斤。" ++
          "兩人一減一加，方向相反，但沒有人會因此說這袋米根本沒有重量。" ++
          "如果這袋米實際重 5.3 公斤，兩人都是在修正自己的誤差。",
        "兩家公司的情況相同。調整之前兩者相差 1 年（6 年對 5 年），調整之後相差半年（5 年對 5.5 年）。" ++
          "兩個數字是靠近了，不是分開了。",
        "這不能證明年期一定是認真量度出來的。它只說明這項證據兩種解釋都符合，所以不能單靠它來下判斷。" ++
          "另外，Amazon 調整的只是部分設備，兩家公司涉及的硬件是否相同，文章沒有提供資料。"
      ]
      worked := [
        "以月計算，假設機器實際可以用 64 個月（約 5.3 年）：",
        "",
        "| | 調整前 | 調整後 | 調整前與實際相差 | 調整後與實際相差 |",
        "|---|---|---|---|---|",
        "| Amazon | 72 個月 | 60 個月 | 8 個月 | 4 個月 |",
        "| Meta | 60 個月 | 66 個月 | 4 個月 | 2 個月 |",
        "",
        "兩家公司的誤差都縮小了。"
      ]
      missing :=
        "能夠區分兩種解釋的資料：兩家公司調整的是否同一類設備，各自的理由是甚麼。"
      watch :=
        "兩家公司年報內對調整原因的說明；受影響的設備類別；往後年度有否再調整，方向如何。"
      model :=
        "年期以月計。Meta 調整前的年期以 60 個月計（年報列出的年期範圍下限為 5 年）；" ++
        "只要不超過 61 個月，結果都相同。"
      evidence := [
        proved_by revision_error_table
          "上表的誤差數字。",
        proved_by estimates_converged
          "調整之後兩家公司相差 6 個月，小於調整之前的 12 個月。",
        proved_by opposite_revisions_can_both_improve
          "實際年期若為 64 個月，兩家公司調整之後都更接近實際。"
      ] }
  , { id := "BUR-4"
      kind := .unverifiable
      severity := .medium
      title := "三個關鍵數字只有答案，沒有算式"
      oneLine :=
        "1,760 億美元、26.9%、20.8% 這三個數字，公開部分沒有交代怎樣計算，所以無法檢查。"
      articleSays :=
        "2026 至 2028 年少記折舊約 1,760 億美元；到 2028 年，Oracle 盈利高估 26.9%，Meta 高估 20.8%。"
      problem := [
        "要重算這些數字，至少需要四項資料：各公司每年買多少機器、作者認為合理的年期是多少年、稅率，" ++
          "以及用來比較的盈利基數。公開部分都沒有列出。",
        "這就像一份只寫了答案的功課：答案可能是對的，但旁人無從檢查。" ++
          "詳細計算可能載於付費文章，本專案沒有閱讀付費內容，所以只能如實記錄為無法覆核。"
      ]
      worked := []
      missing :=
        "各公司每年買多少機器、作者認為合理的年期、稅率，以及用來比較的盈利基數。" ++
        "有了這四項資料，可以用本專案的折舊模型直接重算。"
      watch := "作者日後有否公開計算方法；其他人用公開年報數字重算的結果是否接近。"
      model := "不適用。"
      evidence := [
        .notFormalizable "缺少每年買機器的金額、合理年期、稅率和盈利基數四項資料。"
      ] }
  ]
  notChecked := [
    "股份報酬與回購的論點（同一系列文章的另一部分）。",
    "以思科類比 Nvidia 的歷史比較。",
    "付費文章的全部內容。",
    "減值：例子假設不計減值。如果舊設備需要提早減值，成本記入帳的時間會提前。"
  ]

end ThesisAudit.Audits.BurryDepreciation
