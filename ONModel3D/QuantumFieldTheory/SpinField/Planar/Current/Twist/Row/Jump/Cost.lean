module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Expense

/-! The combined expense of the initial and final portions of
the ordinary bridges. All dependence on the radii in the loss
per window is through a common two-thirds power and the units
of the unnormalized charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length Critical StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length.Weak (level level_sq)
open NonGaussian (betaChi)

def price (c C : ℝ) :=
  C * 74 * slidingConstant + 2 * (72 * slidingConstant / c)^2 * fee (343 * C)

variable {s t : ℕ} {β n c C W : ℝ}

theorem price_pos (hC : 0 < C) : 0 < price c C :=
  add_pos_of_pos_of_nonneg (mul_pos (by positivity) slidingConstant_pos)
    (mul_nonneg (by positivity) (fee_nonneg (by positivity)))

theorem cost (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : t ≤ s)
    (hc : 0 < c) (hC : 0 ≤ C) (hn : (t:ℝ)^3 ≤ n) (hw : W ≤ C*((s:ℝ)/t)) :
    W * budget β n s t + 2*n*((72*slidingConstant*X β s)/(c*X β s))^2 *
      (fee (343*C) * ((s:ℝ)/t)^(2/3:ℝ) * X β t) ≤
    price c C * ((s:ℝ)/t)^(2/3:ℝ) * n^2 * level β t^2 := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr (ht.trans hs)
  have hx := positive hβ s
  have hsl := slidingConstant_pos
  have hn' : 0 < n := (pow_pos hp 3).trans_le hn
  have hf : 0 ≤ fee (343*C) := fee_nonneg (by positivity)
  have h₀ : 1 ≤ ((s:ℝ)/t)^(2/3:ℝ) :=
    Real.one_le_rpow ((one_le_div hp).mpr (Nat.cast_le.mpr hs)) (by norm_num)
  have h₁ : X β t ≤ n * level β t^2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    rw [level_sq hβ]
    field_simp
  rw [price,add_mul,add_mul,add_mul]
  refine add_le_add ?_ ?_
  · have h₂ : 0 ≤ budget β n s t := by unfold budget; positivity
    refine (mul_le_mul_of_nonneg_right hw h₂).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₀)
        (sq_nonneg n)) (sq_nonneg _))
    unfold budget
    field_simp
  rw [mul_div_mul_right _ _ hx.ne']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
    (by positivity)) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
