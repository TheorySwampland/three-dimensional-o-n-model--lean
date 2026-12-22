module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The scale estimates in `growth/budget.md`. Only the chosen outer
radius is a record. No power comparison between two arbitrary inner
radii is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

open Filter

variable {X : ℕ → ℝ} {p K : ℝ} {j l : ℕ}

/-- The sliding estimate gives (2) with a single additive constant. -/
theorem growth_dyadicLog (hX : ∀ n, 0 < X n) (hK : 0 < K)
    (h : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → X n / (n : ℝ)^2 ≤ K * (X m / (m : ℝ)^2)) :
    Growth (dyadicLog X) (Real.logb 2 K) := by
  intro i j hij
  have hs : X (2^j) / ((2 : ℝ)^j)^2 ≤ K * (X (2^i) / ((2 : ℝ)^i)^2) := by
    simpa only [Nat.cast_pow, Nat.cast_two] using
      h (m := 2 ^ i) (by positivity) (Nat.pow_le_pow_right (by decide) hij)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos (hX _) (by positivity)) hs
  rw [Real.logb_mul hK.ne' (div_pos (hX _) (by positivity)).ne',
    Real.logb_div (hX _).ne' (by positivity), Real.logb_div (hX _).ne' (by positivity),
    Real.logb_pow 2 ((2 : ℝ)^j) 2, Real.logb_pow 2 ((2 : ℝ)^i) 2,
    logb_two_pow, logb_two_pow, Nat.cast_two] at hl
  unfold dyadicLog
  linarith only [hl]

/-- On the dyadic grid the record inequality has constant one. -/
theorem isRecord_dyadicLog_iff (hX : ∀ n, 0 < X n) :
    IsRecord (dyadicLog X) p j ↔ ∀ i ≤ j, X (2^i) / X (2^j) ≤ ((2 : ℝ)^i / 2^j)^p := by
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (div_pos (hX _) (hX _)) (by positivity),
    ← dyadicLog_sub hX, Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (by positivity) (by positivity), logb_two_pow, logb_two_pow]
  constructor <;> intro h <;> linarith only [h]

/-- The same record controls every inner integer radius with loss at most
`2 ^ p`, uniformly in the subsequent choice of block lengths. -/
theorem IsRecord.ratio_le (hr : IsRecord (dyadicLog X) p j)
    (hX : ∀ n, 0 < X n) (hm : Monotone X) (hp : 0 ≤ p) (hl : 0 < l) (hj : l ≤ 2^j) :
    X l / X (2^j) ≤ (2 : ℝ)^p * ((l : ℝ) / 2^j)^p := by
  have h := (logb_div_le_dyadicLog_clog hX hm hp hl).trans
    (add_le_add_left (hr (Nat.clog 2 l) (Nat.clog_le_of_le_pow hj)) p)
  rw [Real.logb_div (hX _).ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (div_pos (hX _) (hX _))
    (by positivity)).mp
  rw [Real.logb_div (hX _).ne' (hX _).ne', Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (by positivity) (by positivity), logb_two_pow]
  unfold dyadicLog at h
  linarith only [h]

/-- An unbounded power ratio at integer radii gives arbitrarily late
dyadic records at exactly the same exponent. -/
theorem frequently_dyadic_record (hX : ∀ n, 0 < X n) (hm : Monotone X)
    (hp : 0 ≤ p) (hu : ∀ C : ℝ, ∃ r : ℕ, 0 < r ∧ C < X r / (r : ℝ)^p) :
    ∃ᶠ j in atTop, IsRecord (dyadicLog X) p j :=
  frequently_record (unbounded_dyadicLog_sub hX hm hp hu)

/-- The unbounded endpoint in `large-charge/strictendpoint.md` suffices.
There is no need to strengthen it to a strict gain in the exponent. -/
theorem frequently_three_halves_record (hX : ∀ n, 0 < X n) (hm : Monotone X)
    (hu : ∀ C : ℝ, ∃ r : ℕ, 0 < r ∧ C < X r / (r : ℝ)^(3 / 2 : ℝ)) :
    ∃ᶠ j in atTop, IsRecord (dyadicLog X) (3 / 2) j :=
  frequently_dyadic_record hX hm (by norm_num) hu

/-- Convert a power lower bound such as (5) of `os/reflection.md`. -/
theorem dyadicLog_lower_of_rpow {c q : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → c * (n : ℝ)^q ≤ X n) (j : ℕ) :
    q * j - (-Real.logb 2 c) ≤ dyadicLog X j := by
  have hs : c * ((2 : ℝ)^j)^q ≤ X (2^j) := by
    simpa only [Nat.cast_pow, Nat.cast_two] using h (2^j) (by positivity)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hs
  rw [Real.logb_mul hc.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), logb_two_pow] at hl
  rw [sub_neg_eq_add, add_comm]
  exact hl

/-- A lower bound along an unbounded set of scales suffices to obtain
records at every strictly smaller slope. -/
theorem frequently_record_of_lower {x : ℕ → ℝ} {q C : ℝ} (hpq : p < q)
    (h : ∃ᶠ n in atTop, q * n - C ≤ x n) :
    ∃ᶠ j in atTop, IsRecord x p j := by
  apply frequently_record
  intro b
  obtain ⟨a, ha⟩ := exists_nat_gt ((b + C) / (q - p))
  obtain ⟨n, hn, hx⟩ := frequently_atTop.mp h a
  have hd := (div_lt_iff₀ (sub_pos.mpr hpq)).mp (ha.trans_le (Nat.cast_le.mpr hn))
  exact ⟨n, by linarith only [hd, hx]⟩

/-- The outer scale used in `selection/density.md`, for which a
four-thirds lower bound already gives enough growth. -/
theorem frequently_five_quarters_record {x : ℕ → ℝ} {C : ℝ}
    (h : ∀ n : ℕ, (4 / 3 : ℝ) * n - C ≤ x n) :
    ∃ᶠ j in atTop, IsRecord x (5 / 4) j :=
  frequently_record_of_lower (by norm_num : (5 / 4 : ℝ) < 4 / 3)
    (Eventually.of_forall h).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
