module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed rectangle with horizontal half width one propagates control from the lower edge to its center. The gain is an absolute constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior

open Complex Set Metric Bornology
open scoped Real Topology
open Stress.Fixed.Construction.Mesh.Rotation.Seam
  (multiplier differentiable_multiplier norm_multiplier)

variable {a B k : ℝ} {F : ℂ → ℂ}

def gain := Real.exp (-(π/2*(π/2))) - Real.exp (-(π/2*π))

theorem gain_pos : 0 < gain := by
  unfold gain
  rw [sub_pos,Real.exp_lt_exp]
  apply neg_lt_neg
  exact mul_lt_mul_of_pos_left (half_lt_self Real.pi_pos) (half_pos Real.pi_pos)

def rate := max 1 (2/gain)

theorem rate_ge : 1 ≤ rate := le_max_left ..

theorem decay : 2 ≤ rate*gain := (div_le_iff₀ gain_pos).mp (le_max_right ..)

def ceiling (a : ℝ) := Real.exp (a * Real.exp (-(π/2*π)))

theorem base (ha : 0 ≤ a) (hB : 0 ≤ B) (z : ℂ) (hz : z.im = 0)
    (hf : ‖F z‖ ≤ B * Real.exp (-a)) :
    ‖F z * multiplier (π/2) a z‖ ≤ B * ceiling a := by
  rw [norm_mul,norm_multiplier,hz,mul_zero,neg_zero,Real.exp_zero,one_mul]
  refine (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,ceiling]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [Real.exp_le_exp]
  linarith only [mul_le_of_le_one_right ha (Real.cos_le_one (π/2*z.re)),
    mul_nonneg ha (Real.exp_pos (-(π/2*π))).le]

theorem edge (ha : 0 ≤ a) (hB : 0 ≤ B) (z : ℂ)
    (hz : z.im = π ∨ z.re = -1 ∨ z.re = 1) (hf : ‖F z‖ ≤ B) :
    ‖F z * multiplier (π/2) a z‖ ≤ B * ceiling a := by
  rw [norm_mul,norm_multiplier]
  refine (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans ?_
  apply mul_le_mul_of_nonneg_left _ hB
  rw [ceiling,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ ha
  rcases hz with he|he|he
  · rw [he]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  · rw [he,mul_neg_one,Real.cos_neg,Real.cos_pi_div_two,mul_zero]
    exact (Real.exp_pos _).le
  rw [he,mul_one,Real.cos_pi_div_two,mul_zero]
  exact (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior
end
