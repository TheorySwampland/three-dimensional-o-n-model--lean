module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Mirror.Chain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Mirror.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Result

/-! The reflected estimates of a boundary state, large-charge/tensorhardy.md (8), (9)
and the drop of the ordinary axial values, continuity/prediction.md (6). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem drop (h : BoundaryState β ν) (A : ℝ) : ∃ m : ℕ, 0 < m ∧ ∀ r : ℕ, 1 ≤ r →
    A * axial i j ν (m * r) ≤ axial i j ν r := by
  obtain ⟨hr,hs,-⟩ := reflected h
  obtain ⟨m,hm,hd⟩ := QuantumFieldTheory.SpinField.Critical.Drop.fixed_axial_drop
    ⟨hr,hs,fun x => (h.point x).1⟩ (lt_max_of_lt_right one_pos : 0 < max A 1)
  refine ⟨m,hm,fun r h₁ => ?_⟩
  have ht := hd r h₁
  have hN : (0:ℝ) ≤ 2 / N := by positivity
  simp only [axial,charge_one h.stationary h.isotropic]
  have hg := (h.point (axis (m * r))).1
  calc A * (2 / N * spinTwoPoint ν (axis (m * r)))
      = 2 / N * (A * spinTwoPoint ν (axis (m * r))) := by ring
    _ ≤ 2 / N * (max A 1 * spinTwoPoint ν (axis (m * r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hg) hN
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hN

theorem reflect (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) : Reflected i j ν :=
  ⟨drop h,chain h hij e,mirror h hij e⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
