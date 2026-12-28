module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A polynomial prefactor is harmless after a single reverse comparison.
Both error sources use the same logarithmic threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Heat

open Real

variable {γ c C a M : ℝ}

private theorem power_absorb (D q : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∀ᶠ M : ℝ in atTop, D * M ^ q ≤ exp (a * M ^ γ) := by
  have h := (tendsto_exp_mul_div_rpow_atTop (q / γ) a ha).comp (tendsto_rpow_atTop hγ)
  filter_upwards [h.eventually_ge_atTop D, eventually_gt_atTop (0 : ℝ)] with M hM hM'
  change D ≤ exp (a * M ^ γ) / (M ^ γ) ^ (q / γ) at hM
  rw [← Real.rpow_mul hM'.le, mul_div_cancel₀ _ hγ.ne'] at hM
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hM' _)).mp hM

/-- The deterministic logarithmic threshold is `a * M / 4`. -/
def rate (γ c a : ℝ) : ℝ := min (a / 4) (c * (a / 4) ^ γ / 4)

theorem rate_pos (hc : 0 < c) (ha : 0 < a) : 0 < rate γ c a := by
  unfold rate
  positivity

theorem threshold (D q : ℝ) (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, D * M ^ q * exp (-(a * M)) ≤
      exp (-(a / 4 * M)) * exp (-(a / 4 * M)) := by
  filter_upwards [power_absorb D q (half_pos ha) zero_lt_one] with M hm
  rw [Real.rpow_one] at hm
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq ?_
  rw [← exp_add, ← exp_add]
  congr 1
  ring

private theorem sqrt_exp (x : ℝ) : √(exp x) = exp (x / 2) := by
  have hs : exp x = exp (x / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  rw [hs, Real.sqrt_sq (exp_pos _).le]

theorem cost (D q : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, exp (-(a / 4 * M)) +
        D * M ^ q * √(C * exp (-(c * (a / 4 * M) ^ γ))) ≤
      2 * exp (-(rate γ c a * M ^ γ)) := by
  let b := c * (a / 4) ^ γ / 4
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [power_absorb (D * √C) q hb hγ, eventually_ge_atTop (1 : ℝ)] with M hM hm
  have hm' := zero_le_one.trans hm
  rw [two_mul]
  apply add_le_add
  · apply exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul (min_le_left _ _) (Real.rpow_le_self_of_one_le hm hγ')
      (by positivity) (by positivity))
  rw [Real.sqrt_mul hC, sqrt_exp, Real.mul_rpow (by positivity) hm']
  rw [← mul_assoc, mul_right_comm D]
  refine (mul_le_mul_of_nonneg_right hM (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have hmin : rate γ c a * M ^ γ ≤ b * M ^ γ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  unfold b at *
  linarith only [hmin]

end Heat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
