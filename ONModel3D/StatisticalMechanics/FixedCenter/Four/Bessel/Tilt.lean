module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential tilt of the total multiplicity multiplies the strength
by the exponential of the tilt. The two linear bounds on the conditional
mean integrate to uniform upper bounds for both exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

variable {d v : ℝ}

theorem term_exp (d v : ℝ) (j n : ℕ) :
    term d j n * Real.exp (v * ((j : ℝ) + 2 * n)) = term (d * Real.exp v) j n := by
  have h : v * ((j : ℝ) + 2 * n) = ((j + n : ℕ) : ℝ) * v + n * v := by
    rw [Nat.cast_add]
    ring
  rw [h, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, term, term,
    show d * Real.exp v / 2 = d / 2 * Real.exp v by ring, mul_pow, mul_pow]
  ring

theorem hasSum_exp (d v : ℝ) (j : ℕ) :
    HasSum (fun n => term d j n * Real.exp (v * ((j : ℝ) + 2 * n))) (I (d * Real.exp v) j) :=
  (hasSum_I _ _).congr_fun (term_exp d v j)

theorem cost_increasing (hd : 0 < d) (j : ℕ) :
    Monotone (fun t => t * j + d * Real.exp t - Real.log (I (d * Real.exp t) j)) := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun t =>
    1 * (j : ℝ) + d * Real.exp t - psi (d * Real.exp t) j)
  · intro t
    exact (((hasDerivAt_id' t).mul_const (j : ℝ)).fun_add
      ((Real.hasDerivAt_exp t).const_mul d)).fun_sub (hasDerivAt_log_scale hd j t)
  · intro t
    rw [Pi.zero_apply, sub_nonneg, one_mul]
    exact psi_le_add (mul_pos hd (Real.exp_pos _)) j

theorem gain_increasing (hd : 0 < d) (j : ℕ) :
    Monotone (fun t => Real.log (I (d * Real.exp t) j) + t - d * Real.exp t) := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun t =>
    psi (d * Real.exp t) j + 1 - d * Real.exp t)
  · intro t
    exact ((hasDerivAt_log_scale hd j t).fun_add (hasDerivAt_id' t)).fun_sub
      ((Real.hasDerivAt_exp t).const_mul d)
  · intro t
    rw [Pi.zero_apply, sub_nonneg]
    exact sub_le_iff_le_add.mp (psi_zero_ge (mul_pos hd (Real.exp_pos _)) j)

theorem I_up (hd : 0 < d) (hv : 0 ≤ v) (j : ℕ) :
    I (d * Real.exp v) j ≤ I d j * Real.exp (v * j + d * (Real.exp v - 1)) := by
  have h := cost_increasing hd j hv
  simp only [Real.exp_zero, mul_one] at h
  rw [← Real.log_le_log_iff (I_pos (mul_pos hd (Real.exp_pos _)) _)
    (mul_pos (I_pos hd _) (Real.exp_pos _)), Real.log_mul (I_pos hd _).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  linarith only [h]

theorem I_lower_tilt (hd : 0 < d) (hv : v ≤ 0) (j : ℕ) :
    I (d * Real.exp v) j ≤ I d j * Real.exp (d * (Real.exp v - 1) - v) := by
  have h := gain_increasing hd j hv
  simp only [Real.exp_zero, mul_one] at h
  rw [← Real.log_le_log_iff (I_pos (mul_pos hd (Real.exp_pos _)) _)
    (mul_pos (I_pos hd _) (Real.exp_pos _)), Real.log_mul (I_pos hd _).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  linarith only [h]

theorem I_down (hd : 0 < d) (j : ℕ) :
    I (d / Real.exp 1) j ≤ I d j * Real.exp (1 - (1 - 1 / Real.exp 1) * d) := by
  have h := I_lower_tilt hd (neg_nonpos.mpr zero_le_one) j
  rw [Real.exp_neg, ← div_eq_mul_inv] at h
  exact h.trans_eq (congrArg (fun c => I d j * Real.exp c) (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
