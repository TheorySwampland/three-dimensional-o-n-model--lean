module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Cost.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Fit.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A coarse power bound absorbs the logarithmic preparation loss and the three strip counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost

open Set Metric
open Refined.Cell (strip tile index anchor envelope wide sheets)
open Refined.Boundary (count factor)

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {u a d C r : ℝ} {D : ι → Set ℂ} {c : ℂ}

open Fit (amount third)

theorem logarithm (ha : 0 < a) (hs : a ≤ 1) :
    1 + |Real.log a| ≤ 1/a := by
  rw [abs_of_nonpos (Real.log_nonpos ha.le hs),one_div,← Real.log_inv]
  linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr ha)]

theorem packet (hC : 0 ≤ C) (ha : 0 < a) (hs : a ≤ 1) :
    amount C a + 8 ≤ (C*3^32+8)*(1/a)^32 := by
  have ht := mul_pos Fit.pos ha
  have hu := (mul_le_of_le_one_left ha.le Fit.upper).trans hs
  have hl := pow_le_pow_left₀ (by positivity) (logarithm ht hu) 30
  have hm : amount C a ≤ C*3^32*(1/a)^32 := by
    refine (mul_le_mul_of_nonneg_left hl (show 0 ≤ C*(1/(third*a))^2 by positivity)).trans_eq ?_
    rw [mul_assoc,← pow_add,show 1/(third*a) = 3*(1/a) by unfold third; ring,mul_pow]
    rw [mul_assoc]
  rw [add_mul]
  exact add_le_add hm (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (reciprocal ha hs)))

def coefficient (C : ℝ) := 2*leading*(2*(C*3^32+8))

theorem positive (hC : 0 ≤ C) : 0 < coefficient C := by unfold coefficient leading; positivity

theorem price (hC : 0 ≤ C) (hu : u ∈ Ioo (1:ℝ) 2)
    (ha : 0 < a) (hs : a ≤ 1) (hd : a ≤ d) (hr : 1 ≤ r) (D : ι → Set ℂ) :
    2 * factor (Plate.width (sheets u d D)) * (2*(amount C a+8)*r^31) ≤
      coefficient C * (1/a)^35 * r^31 := by
  have h₁ := cubic hu ha hs hd D
  have h₂ := packet hC ha hs
  have h₃ := Fit.nonnegative hC a
  have h₄ : 0 < leading := by unfold leading; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ zero_le_two)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ zero_le_two) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  unfold coefficient
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost
end
