module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Phase.Trigonometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! A lower chord bound for the registered polar frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase

open Set Metric Real
open Bow.Fan (Chart)
open scoped ComplexConjugate RealInnerProductSpace

variable {g : Chart} {r a b j φ χ u : ℝ} {z : ℂ}

theorem turn (v : Sites g r) (φ χ : ℝ) :
    ⟪rotate g r (φ+χ),rotate g r φ⟫ = cos χ := by
  have h : ⟪ray g r,normal g r⟫ = 0 := (real_inner_comm ..).trans (normal_perp g r)
  simp only [rotate,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    normal_perp,h,real_inner_self_eq_norm_sq,v.normal_norm,v.ray_norm,sin_add,cos_add]
  linear_combination cos χ*(sin_sq_add_cos_sq φ)

theorem length (v : Sites g r) (j φ : ℝ) (hc : |χ| ≤ π) :
    |χ| / 25 ≤ dist (P g r j (φ+χ)) (P g r j φ) := by
  have hr : (2:ℝ)/25 ≤ size g r j := v.size.1.trans (size_range v j).1
  have he : |χ|/2 ≤ ‖rotate g r (φ+χ) - rotate g r φ‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),div_pow,sq_abs,norm_sub_sq_real,
      rotate_unit v.pos v.start,rotate_unit v.pos v.start,turn v]
    linarith only [arc_bound hc]
  rw [dist_eq_norm,P,P,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg (size_pos v.pos j).le]
  exact le_trans (le_of_eq (show |χ| / 25 = 2/25 * (|χ|/2) by ring))
    (mul_le_mul hr he (by positivity) (size_pos v.pos j).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase
end
