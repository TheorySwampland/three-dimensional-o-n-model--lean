module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeRectangle
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The dyadic scales used to remove the spectral cutoff. The geometric
tail starts once the logarithmic threshold for the chosen aspect ratio
is reached. The constants are independent of the component word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Real Filter

/-- s is the number of letters, one more than the number of gaps. -/
def scale (D : ℝ) (s j : ℕ) := (2 : ℝ)^j * (D * log (exp 1 + s))

def threshold (D : ℝ) (s : ℕ) (x : ℝ) := D * (log (exp 1 + s) + log (1+x))

variable {D x q a : ℝ} {s j : ℕ}

theorem log_letters (s : ℕ) : 1 ≤ log (exp 1 + s) := by
  exact (log_exp 1).symm.le.trans (log_le_log (exp_pos _) (le_add_of_nonneg_right (by positivity)))

theorem scale_succ (D : ℝ) (s j : ℕ) : scale D s (j+1) = 2 * scale D s j := by
  rw [scale,scale,pow_succ]
  ring

theorem scale_one (hD : 1 ≤ D) (s j : ℕ) : 1 ≤ scale D s j :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_mul_of_one_le_of_one_le hD (log_letters s))

theorem scale_index (hD : 1 ≤ D) (s j : ℕ) : (j+1 : ℝ) ≤ scale D s j := by
  have hj : (j+1 : ℝ) ≤ 2^j := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j)))
  exact hj.trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le hD (log_letters s)))

theorem scale_mono (hD : 1 ≤ D) (s : ℕ) : Monotone (scale D s) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [scale_succ]
  linarith [scale_one hD s j]

theorem scale_base (hD : 1 ≤ D) (s j : ℕ) : D * log (exp 1 + s) ≤ scale D s j := by
  simpa only [scale,pow_zero,one_mul] using (scale_mono hD s (Nat.zero_le j))

theorem scale_covers (hD : 1 ≤ D) (s : ℕ) (hx : 0 ≤ x) :
    ∃ j : ℕ, threshold D s x ≤ scale D s j ∧ scale D s j ≤ 2 * threshold D s x := by
  let B := D * log (exp 1 + s)
  have hb : 0 < B := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hD (log_letters s))
  have hq : 1 ≤ threshold D s x / B := (one_le_div hb).mpr
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (log_nonneg (by linarith : 1 ≤ 1+x))) (by linarith))
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hq (show (1:ℝ) < 2 by norm_num)
  refine ⟨j+1,((div_lt_iff₀ hb).mp hj').le,?_⟩
  rw [scale_succ]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp hj) (by norm_num)

theorem scale_eventually (hD : 1 ≤ D) (s : ℕ) (Q : ℝ) :
    ∀ᶠ j in atTop, Q ≤ scale D s j := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Q)] with j hj
  exact (hj.trans (by linarith : (j:ℝ) ≤ j+1)).trans (scale_index hD s j)

/-- Once the aspect-ratio threshold is reached, at least the indicated
double exponential is left in the harmonic-measure estimate. -/
theorem gain_exp (ha : 0 < a) (hD : 32*(1+|log a|) ≤ D) (hx : 0 < x)
    (hq : threshold D s x ≤ q) : exp (q/32) ≤ a * x⁻¹ * exp (q/16) := by
  have hs := log_letters s
  have hl := log_nonneg (by linarith : 1 ≤ 1+x)
  have he : log x - log a ≤ q/32 := by
    have h := (mul_le_mul_of_nonneg_right hD (by linarith :
      0 ≤ log (exp 1 + s) + log (1+x))).trans hq
    have hx' := log_le_log hx (by linarith : x ≤ 1+x)
    nlinarith [neg_le_abs (log a), abs_nonneg (log a)]
  rw [← exp_log ha,← exp_log hx,← exp_neg,← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
