module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic control of the change from order zero on a strong edge.
The same Wronskian comparison works down to every positive strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

variable {d : ℝ} {j : ℕ}

theorem order_margin (hd : 0 < d) (hj : 0 < j) :
    d * (psi d j - psi d 0 + (j : ℝ) ^ 2) ≤ 3 * (j : ℝ) ^ 2 * (psi d j + psi d 0) := by
  have hj' : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have h₁ : psi d j - psi d 0 ≤ (j : ℝ) ^ 2 := by
    have h := psi_diff hd (Nat.zero_le j)
    rw [Nat.cast_zero, sub_zero] at h
    exact h.trans (by nlinarith only [hj'])
  have h₂ : 2 * d ≤ 3 * (psi d j + psi d 0) := by
    linarith only [psi_zero_ge hd j, psi_zero_ge hd 0, psi_ge hd j, psi_nonneg hd 0, hj']
  calc
    _ ≤ d * ((j : ℝ) ^ 2 + (j : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) hd.le
    _ = (2 * d) * (j : ℝ) ^ 2 := by ring
    _ ≤ 3 * (psi d j + psi d 0) * (j : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring

theorem scaled_wronskian_le (hd : 0 < d) (hj : 0 < j) :
    d * wronskian j 0 d ≤ 3 * (j : ℝ) ^ 2 * product j 0 d := by
  apply sub_nonneg.mp
  refine from_origin (F := fun x => 3 * (j : ℝ) ^ 2 * product j 0 x - x * wronskian j 0 x)
    ((continuous_const.mul (continuous_product _ _)).sub
      (continuous_id.mul (continuous_wronskian _ _))) ?_ (fun x hx => ?_) hd
  · rw [zero_mul, sub_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (I_nonneg le_rfl _) (I_nonneg le_rfl _))
  · refine ⟨_, ((hasDerivAt_product hx j 0).const_mul _).fun_sub
      ((hasDerivAt_id' x).fun_mul (hasDerivAt_wronskian hx j 0)), ?_⟩
    rw [wronskian_eq hx]
    refine (div_nonneg (mul_nonneg (sub_nonneg.mpr (order_margin hx hj))
      (product_pos hx j 0).le) hx.le).trans_eq ?_
    rw [Nat.cast_zero]
    field_simp
    ring

theorem psi_sub_le (hd : 0 < d) (j : ℕ) :
    psi d j - psi d 0 ≤ 3 * (j : ℝ) ^ 2 / d := by
  rcases j.eq_zero_or_pos with h | h
  · simp [h]
  have hw := scaled_wronskian_le hd h
  rw [wronskian_eq hd, ← mul_assoc] at hw
  rw [le_div_iff₀ hd, mul_comm]
  exact (mul_le_mul_iff_left₀ (product_pos hd j 0)).mp hw

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
