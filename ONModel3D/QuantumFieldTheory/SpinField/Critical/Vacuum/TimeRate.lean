module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeWindow

/-! The logarithmic height and arity factors in os/time.md (1), (6).
Only the constants in the fixed window bound determine the quadratic
exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterVI MeasureTheory Filter
open scoped Topology

variable {k : ℕ} {C D : ℝ} {z : OSIITimeGapSpace k}

theorem one_add_le_pow_three (k : ℕ) : (k : ℝ) + 1 ≤ 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) k]

theorem timeQ_ge_one [NeZero k] (hD : 1 ≤ D) (hz : z ∈ osiiTimeRightHalfPlane k) :
    1 ≤ timeQ D z := by
  have h₁ : 1 ≤ Real.log (Real.exp 1 + (k+1 : ℝ)) := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (show (0 : ℝ) ≤ k+1 by positivity)))
  have h₂ := Real.log_nonneg (le_add_of_nonneg_right
    (div_nonneg (norm_nonneg z) (gap_pos hz).le))
  exact one_le_mul_of_one_le_of_one_le hD (h₁.trans (le_add_of_nonneg_right h₂))

theorem timeQ_upper [NeZero k] (hD : 1 ≤ D) (hz : z ∈ osiiTimeRightHalfPlane k) :
    timeQ D z ≤ 5 * D * 3^k * (1+‖z‖) * (1+(osiiTimeBoundaryDistance k z)⁻¹) := by
  let b := (osiiTimeBoundaryDistance k z)⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (gap_pos hz).le
  have hpow : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num)
  have hlog : Real.log (Real.exp 1 + (k+1 : ℝ)) ≤ 4 * 3^k :=
    (Real.log_le_self (by positivity)).trans (by
      linarith [Real.exp_one_lt_d9,one_add_le_pow_three k])
  have hlog' : Real.log (1 + ‖z‖ / osiiTimeBoundaryDistance k z) ≤ ‖z‖ * b := by
    rw [div_eq_mul_inv]
    exact (Real.log_le_sub_one_of_pos (show 0 < 1 + ‖z‖ * b by positivity)).trans_eq
      (add_sub_cancel_left _ _)
  have h₁ : 4 * 3^k ≤ 4 * 3^k * (1+‖z‖) * (1+b) :=
    (le_mul_of_one_le_right (by positivity) (by simp)).trans
      (le_mul_of_one_le_right (by positivity) (by simpa using hb))
  have h₂ : ‖z‖ * b ≤ 3^k * (1+‖z‖) * (1+b) := by
    apply mul_le_mul _ (le_add_of_nonneg_left zero_le_one) hb (by positivity)
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) hpow)
  exact (mul_le_mul_of_nonneg_left (add_le_add (hlog.trans h₁) (hlog'.trans h₂))
    (zero_le_one.trans hD)).trans_eq (by unfold b; ring)

def windowRate (C D : ℝ) : ℕ := 2 * (⌈Real.sqrt (69160*C*D)⌉₊ + 1)

theorem windowRate_bound [NeZero k] (C D : ℝ) :
    (Real.sqrt (69160*C*D) * 3^k)^(k+1) ≤ 3^(windowRate C D*k*k) := by
  let n := ⌈Real.sqrt (69160*C*D)⌉₊
  have hm : Real.sqrt (69160*C*D) ≤ 3^n :=
    (Nat.le_ceil _).trans ((le_add_of_nonneg_right zero_le_one).trans (one_add_le_pow_three n))
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h₁ : n + k ≤ (n+1)*k := by nlinarith [Nat.le_mul_of_pos_right n hk]
  have h₂ : k+1 ≤ 2*k := by omega
  have h₃ : (n+k)*(k+1) ≤ windowRate C D*k*k :=
    (Nat.mul_le_mul h₁ h₂).trans_eq (by change _ = 2 * (n+1) * k * k; ring)
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hm (by positivity)) _).trans ?_
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
