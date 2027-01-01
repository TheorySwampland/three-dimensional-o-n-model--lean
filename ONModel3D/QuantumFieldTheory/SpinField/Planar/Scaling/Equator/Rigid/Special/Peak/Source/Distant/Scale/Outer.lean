module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Scale.Signal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Even a slightly superlinear gain across the exterior guard
absorbs all calibration losses. A point term instead brings the
full local dose, allowing an extra endpoint weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Scale

open Real Set Filter
variable {δ k r X H K B T φ : ℝ}
namespace Range
variable (h : Range δ k)
include h

theorem gain (hH : 1 ≤ H) (hx : 1 ≤ X) (hb : 0 < B) (hs : B ≤ X*k^δ)
    (hp : 1+100*δ ≤ φ) (ht : φ ≤ 9/8) :
    signal δ H k * k^(-3+2*δ) * (k/B)^(-φ) ≤ outer δ H X k := by
  have hk := h.pos
  have h₀ := one_pos.trans_le hH
  have h₁ := one_pos.trans_le hx
  have h₂ : 0 < φ := by linarith only [hp,h.small.1]
  have he : B^φ ≤ X^(9/8:ℝ)*k^(δ*φ) := by
    refine (rpow_le_rpow hb.le hs h₂.le).trans ?_
    rw [mul_rpow h₁.le (rpow_nonneg hk.le _),← rpow_mul hk.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hx ht) (rpow_nonneg hk.le _)
  rw [div_rpow hk.le hb.le,div_eq_mul_inv (k^(-φ)),← rpow_neg hb.le,neg_neg]
  have hj : δ + (-3+2*δ) + -φ + δ*φ ≤ -4-2*δ := by
    linarith only [hp,h.small.1,mul_le_mul_of_nonneg_left ht h.small.1.le]
  unfold signal outer
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (rpow_nonneg hk.le _)) (by positivity)).trans ?_
  have hm := rpow_le_rpow_of_exponent_le h.mark hj
  rw [rpow_add hk,rpow_add hk,rpow_add hk] at hm
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hH (by decide : 2 ≠ (0:ℕ)))
      (rpow_nonneg h₁.le (9/8:ℝ))) hm (by positivity) (by positivity))
  ring

theorem point (hH : 1 ≤ H) (hx : 1 ≤ X) :
    (1+k)^(1/16:ℝ)*signal δ H k*thin δ k ≤ 2 * outer δ H X k := by
  have hk := h.pos
  have h₀ := one_pos.trans_le hH
  have h₁ := one_pos.trans_le hx
  have he : (1+k)^(1/16:ℝ) ≤ 2*k^(1/16:ℝ) := by
    refine (rpow_le_rpow (by positivity) (by linarith only [h.mark] : 1+k ≤ 2*k)
      (by norm_num : (0:ℝ) ≤ 1/16)).trans ?_
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hk.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le one_le_two
      (by norm_num : (1/16:ℝ) ≤ 1)).trans_eq (rpow_one _)) (rpow_nonneg hk.le _)
  have ht := rpow_le_rpow_of_exponent_le h.mark
    (show 1/16+δ+(-(17/4:ℝ)+δ) ≤ -4-2*δ by linarith only [h.small.2])
  rw [rpow_add hk,rpow_add hk] at ht
  unfold signal thin outer
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity))
    (by positivity)).trans ?_
  have hu : H ≤ H^2*X^(9/8:ℝ) := (le_self_pow₀ hH (by decide : 2 ≠ (0:ℕ))).trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_rpow hx (by norm_num)))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mul_le_mul hu ht (by positivity) (by positivity)) zero_le_two)

end Range

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Scale
end
