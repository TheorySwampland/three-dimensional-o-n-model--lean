module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate a small uniform bound with a Lipschitz estimate
in the transverse variable, retaining the sensor radius units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)

theorem blend {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ a^(7/8:ℝ) * b^(1/8:ℝ) := by
  have hp := le_min ha hb
  refine le_trans ?_ (mul_le_mul (Real.rpow_le_rpow hp (min_le_left a b)
    (by norm_num : (0:ℝ) ≤ 7/8)) (Real.rpow_le_rpow hp (min_le_right a b)
      (by norm_num : (0:ℝ) ≤ 1/8)) (by positivity) (by positivity))
  rw [← Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num)]
  norm_num

theorem holder {a B C k : ℝ} {x : Point 2} {f : Point 2 → ℝ} (ha : 0 < a) (hb : 0 < B)
    (hc : 0 < C) (hk : 0 < k) (h : Function.support f ⊆ closedBall (B • x) B)
    (h₀ : ∀ w, |f w| ≤ C * a) (h₁ : ∀ w, |f w| ≤ C * (1+B/k))
    (h₂ : ∀ w y, |f w-f y| ≤ 2*C*k⁻¹*‖w-y‖) :
    Moment.Test B x (fun w => f w / (2*C*a^(7/8:ℝ)*(1+B/k)^(1/8:ℝ))) := by
  have hp : 0 < 2*C*a^(7/8:ℝ)*(1+B/k)^(1/8:ℝ) := by positivity
  refine ⟨?_,?_,?_⟩
  · intro w hw
    apply h
    exact fun he => hw (by change f w / _ = 0; rw [show f w = 0 from he,zero_div])
  · intro w
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,mul_assoc (2*C)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (blend ha.le (by positivity))
      (by positivity : 0 ≤ 2*C))
    rw [mul_min_of_nonneg _ _ (by positivity),le_min_iff]
    constructor
    · linarith only [h₀ w,mul_pos hc ha]
    linarith only [h₁ w,show 0 < C*(1+B/k) by positivity]
  intro w y
  have hu : |f w-f y| ≤ 2*C * min a ((1+B/k)*(‖w-y‖/B)) := by
    rw [mul_min_of_nonneg _ _ (by positivity),le_min_iff]
    constructor
    · have ht := abs_sub_le (f w) 0 (f y)
      rw [sub_zero,zero_sub,abs_neg] at ht
      linarith only [ht,h₀ w,h₀ y]
    apply (h₂ w y).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_of_le (by positivity) (by field_simp; exact le_rfl)) (by positivity)
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,dist_eq_norm]
  refine hu.trans ((mul_le_mul_of_nonneg_left (blend ha.le (by positivity))
    (by positivity : 0 ≤ 2*C)).trans_eq ?_)
  rw [Real.mul_rpow (show 0 ≤ 1+B/k by positivity) (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile
end
