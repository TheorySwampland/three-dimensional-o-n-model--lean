module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Base-two logarithms of box masses. Rounding a positive radius up to
a dyadic radius costs at most one step in the logarithmic normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

/-- The sequence used to rank scales in `growth/budget.md`. -/
def dyadicLog (X : ℕ → ℝ) (j : ℕ) : ℝ := Real.logb 2 (X (2 ^ j))

variable {X : ℕ → ℝ} {p : ℝ} {r : ℕ}

theorem dyadicLog_mono (hX : ∀ n, 0 < X n) (hm : Monotone X) :
    Monotone (dyadicLog X) := by
  intro i j hij
  exact Real.logb_le_logb_of_le (by norm_num) (hX _) (hm (Nat.pow_le_pow_right (by decide) hij))

theorem dyadicLog_nonneg (hX : ∀ n, 1 ≤ X n) (i : ℕ) : 0 ≤ dyadicLog X i :=
  Real.logb_nonneg (by norm_num) (hX _)

theorem logb_two_pow (j : ℕ) : Real.logb 2 ((2 : ℝ) ^ j) = j := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem dyadicLog_sub (hX : ∀ n, 0 < X n) (j i : ℕ) :
    dyadicLog X j - dyadicLog X i = Real.logb 2 (X (2 ^ j) / X (2 ^ i)) :=
  (Real.logb_div (hX _).ne' (hX _).ne').symm

theorem logb_div_dyadic_rpow (hX : ∀ n, 0 < X n) (p : ℝ) (j : ℕ) :
    Real.logb 2 (X (2 ^ j) / ((2 : ℝ) ^ j) ^ p) = dyadicLog X j - p * j := by
  rw [Real.logb_div (hX _).ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), logb_two_pow]
  rfl

/-- An integer radius and its upper dyadic approximation differ by less
than one in the logarithmic coordinate, including at radius one. -/
theorem clog_lt_logb_add_one (hr : 0 < r) : (Nat.clog 2 r : ℝ) < Real.logb 2 r + 1 := by
  rw [← Real.natCeil_logb_natCast, Nat.cast_two]
  exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast hr))

theorem logb_div_le_dyadicLog_clog (hX : ∀ n, 0 < X n) (hm : Monotone X)
    (hp : 0 ≤ p) (hr : 0 < r) :
    Real.logb 2 (X r / (r : ℝ) ^ p) ≤
      dyadicLog X (Nat.clog 2 r) - p * (Nat.clog 2 r : ℝ) + p := by
  have hx : Real.logb 2 (X r) ≤ dyadicLog X (Nat.clog 2 r) :=
    Real.logb_le_logb_of_le (by norm_num) (hX r) (hm (Nat.le_pow_clog (by decide) r))
  have hc := mul_le_mul_of_nonneg_left (clog_lt_logb_add_one hr).le hp
  rw [Real.logb_div (hX _).ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  linarith only [hx, hc]

/-- Unbounded normalized masses can be detected on the dyadic grid.
The exponent does not change when passing to this grid. -/
theorem unbounded_dyadicLog_sub (hX : ∀ n, 0 < X n) (hm : Monotone X)
    (hp : 0 ≤ p) (hu : ∀ C : ℝ, ∃ r : ℕ, 0 < r ∧ C < X r / (r : ℝ) ^ p) :
    ∀ b : ℝ, ∃ j : ℕ, b < dyadicLog X j - p * j := by
  intro b
  obtain ⟨r, hr, hx⟩ := hu ((2 : ℝ) ^ (b + p))
  have h := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
    (div_pos (hX r) (by positivity : 0 < (r : ℝ) ^ p))).mpr hx
  exact ⟨Nat.clog 2 r, lt_of_add_lt_add_right (h.trans_le (logb_div_le_dyadicLog_clog hX hm hp hr))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
