/-
  ThesisAudit.Finance

  可重用的財務模型。全部用自然數寫成，不依賴 Mathlib，
  所以整個專案幾秒內就能編譯完，任何人都可以自行覆核。
-/

namespace ThesisAudit.Finance

/-! ## 直線折舊 -/

/-- 直線折舊、零殘值：成本 `cost`、年期 `life`，資產在第 `age` 年（由 1 起計）的折舊額。 -/
def slDep (cost life age : Nat) : Nat :=
  if 1 ≤ age ∧ age ≤ life then cost / life else 0

/-- 首 `n` 年的累計折舊。 -/
def cumDep (cost life : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumDep cost life n + slDep cost life (n + 1)

theorem slDep_pos (cost life age : Nat) (h1 : 1 ≤ age) (h2 : age ≤ life) :
    slDep cost life age = cost / life := by
  unfold slDep
  exact ite_eq_left ⟨h1, h2⟩

theorem slDep_neg (cost life age : Nat) (h : life < age) :
    slDep cost life age = 0 := by
  unfold slDep
  exact ite_eq_right (by omega)

/-- 累計折舊的封閉式：已過年數與年期取較小者，乘以每年折舊額。 -/
theorem cumDep_eq (cost life : Nat) :
    ∀ n, cumDep cost life n = min n life * (cost / life) := by
  intro n
  induction n with
  | zero => simp [cumDep]
  | succ n ih =>
    show cumDep cost life n + slDep cost life (n + 1) = _
    rw [ih]
    by_cases h : n + 1 ≤ life
    · rw [slDep_pos cost life (n + 1) (by omega) h,
        Nat.min_eq_left (by omega : n ≤ life), Nat.min_eq_left h, Nat.succ_mul]
    · rw [slDep_neg cost life (n + 1) (by omega),
        Nat.min_eq_right (by omega : life ≤ n), Nat.min_eq_right (by omega : life ≤ n + 1),
        Nat.add_zero]

/-- 年期屆滿後，累計折舊等於成本。 -/
theorem cumDep_full (cost life n : Nat) (hdiv : life ∣ cost) (hn : life ≤ n) :
    cumDep cost life n = cost := by
  rw [cumDep_eq, Nat.min_eq_right hn, Nat.mul_div_cancel' hdiv]

/-- **折舊總額守恆**：同一筆資產，無論採用哪一個年期，
    只要兩個年期都已屆滿，累計折舊完全相同。年期只改變費用入帳的時間。 -/
theorem total_depreciation_invariant (cost l₁ l₂ n : Nat)
    (h₁ : l₁ ∣ cost) (h₂ : l₂ ∣ cost) (hn₁ : l₁ ≤ n) (hn₂ : l₂ ≤ n) :
    cumDep cost l₁ n = cumDep cost l₂ n := by
  rw [cumDep_full cost l₁ n h₁ hn₁, cumDep_full cost l₂ n h₂ hn₂]

/-! ## 多批資產合計的折舊 -/

/-- 每年購入一批資產（第 `s` 年的資本開支為 `capex s`，由第 0 年起計），
    資產在購入當年開始折舊。回傳第 `t` 年所有批次合計的折舊額。 -/
def fleetDep (capex : Nat → Nat) (life t : Nat) : Nat :=
  (List.range (t + 1)).foldl (fun acc s => acc + slDep (capex s) life (t - s + 1)) 0

/-- 第 0 年至第 `n - 1` 年的累計合計折舊。 -/
def cumFleetDep (capex : Nat → Nat) (life : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumFleetDep capex life n + fleetDep capex life n

/-! ## 年化回報 -/

/-- 盈利每年增長 `g`%，估值倍數由 `m₀` 變為 `m₁`，歷時 `T` 年，
    年化股價回報是否至少 `r`%。

    股價 = 每股盈利 × 倍數，所以 `(1 + 回報)^T = (1 + g)^T · m₁ / m₀`。
    兩邊同乘分母後變成整數不等式，不需要開方：
    `(100 + r)^T · m₀ ≤ (100 + g)^T · m₁`。不計股息。 -/
abbrev reaches (g m₀ m₁ T r : Nat) : Prop :=
  (100 + r) ^ T * m₀ ≤ (100 + g) ^ T * m₁

/-- 年化回報是否落在 `[lo%, hi%)` 區間內。 -/
abbrev inBand (g m₀ m₁ T lo hi : Nat) : Prop :=
  reaches g m₀ m₁ T lo ∧ ¬ reaches g m₀ m₁ T hi

/-! ## 雜項 -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- 兩個自然數之差的絕對值。 -/
abbrev absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

end ThesisAudit.Finance
