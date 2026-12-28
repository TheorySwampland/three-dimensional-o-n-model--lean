module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Ground

/-! Distinct nonzero charges have orthogonal ranges on all vectors.
For positive inputs this follows by testing a projected vector
against the other ground state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter MeasureTheory
open scoped InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (PositivePlane Order)

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} [CompleteSpace P.E]
  {A : Frame P (u : Filter ι)} {χ ψ : P.Charge} {x : P.E}
  (ha : PositivePlane A) (ho : Order P χ)

include ha ho

theorem other_pos (he : χ ≠ ψ) (hx : x ∈ P.positive) : P.project ψ (P.project χ x) = 0 := by
  apply vanishes (positive ha ho hx)
  rw [symmetric ho,P.other ψ χ he.symm,inner_zero_right]

theorem other (he : χ ≠ ψ) (x : P.E) : P.project ψ (P.project χ x) = 0 := by
  obtain ⟨y,z,rfl,hy,hz,_⟩ := separate ha ho x
  rw [map_sub,map_sub,other_pos ha ho he hy,other_pos ha ho he hz,sub_zero]

theorem orthogonal (hψ : Order P ψ) (he : χ ≠ ψ) (x y : P.E) :
    ⟪P.project χ x,P.project ψ y⟫_ℝ = 0 := by
  rw [← symmetric hψ,other ha ho he,inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
