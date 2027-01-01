module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Phase.Band
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the representative of an angular displacement
in the principal interval, keeping both sine and cosine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase

open Set Metric Real
open Bow.Fan (Chart)
open scoped ComplexConjugate RealInnerProductSpace

variable {g : Chart} {r a b j φ χ u : ℝ} {z : ℂ}

theorem principal (φ t : ℝ) : ∃ χ : ℝ,
    |χ| ≤ π ∧ cos (φ+χ) = cos t ∧ sin (φ+χ) = sin t := by
  let α : Real.Angle := (t : Real.Angle) - (φ : Real.Angle)
  have hh := α.toReal_mem_Ioc
  refine ⟨α.toReal,abs_le.mpr ⟨hh.1.le,hh.2⟩,?_,?_⟩
  · rw [← Real.Angle.cos_coe,Real.Angle.coe_add,Real.Angle.coe_toReal,
      show (φ:Real.Angle)+α = (t:Real.Angle) from add_sub_cancel _ _,Real.Angle.cos_coe]
  rw [← Real.Angle.sin_coe,Real.Angle.coe_add,Real.Angle.coe_toReal,
    show (φ:Real.Angle)+α = (t:Real.Angle) from add_sub_cancel _ _,Real.Angle.sin_coe]

theorem arc_bound (hc : |χ| ≤ π) : χ^2/4 ≤ 2 - 2*cos χ := by
  have hp : 1/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ pi_pos.le pi_le_four 2]
  linarith only [cos_le_one_sub_mul_cos_sq hc,mul_le_mul_of_nonneg_right hp (sq_nonneg χ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase
end
