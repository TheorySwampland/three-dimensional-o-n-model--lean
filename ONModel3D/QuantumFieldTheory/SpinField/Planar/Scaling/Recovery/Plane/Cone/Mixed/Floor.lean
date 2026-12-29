module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform lower bound at the largest pure order and at the coarsest scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed

theorem floor_base (d : ℕ) : (1/4:ℝ)^d/128 ≤ base d * ratio d ^ 4 := by
  have hr := ratio_le d
  have hs : (1/2:ℝ)^d / 64 ≤ ratio d ^ 3 := by
    conv_rhs => rw [ratio,div_pow,← pow_mul,mul_comm d,pow_mul,show (4:ℝ)^3 = 64 by norm_num]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      (by norm_num)
  calc
    _ = (1/2:ℝ)^d * (1/2) * ((1/2:ℝ)^d/64) := by
      rw [show (1/4:ℝ) = 1/2 * (1/2) by norm_num,mul_pow]
      ring
    _ ≤ (1/2:ℝ)^d * (1-2 * ratio d) * ratio d ^ 3 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hs (by positivity)
        (mul_nonneg (by positivity) (by linarith))
    _ = _ := by rw [← base_ratio]; ring

theorem weight_floor (d m n j : ℕ) (h : n ≤ 4*m) :
    ((1/4:ℝ)^d / 128)^m ≤ weight d m n j := by
  have hr := ratio_positive d
  have hb := base_positive d
  have hl := ratio_le d
  have h₁ : ratio d^(4*m) ≤ ratio d^n :=
    pow_le_pow_of_le_one hr.le (by linarith) h
  calc
    _ ≤ (base d * ratio d^4)^m := pow_le_pow_left₀ (by positivity) (floor_base d) _
    _ = base d^m * ratio d^(4*m) := by rw [mul_pow,pow_mul]
    _ ≤ base d^m * ratio d^n := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ weight d m n j :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ 2 - ratio d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed
end
