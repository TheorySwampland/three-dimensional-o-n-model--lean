module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece

/-! The reverse comparison between the free cube and the full state holds
with the same constants in every row of the band. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction
open NonGaussian MeasureTheory

variable {β : ℝ}

theorem reverseMoment (ht : Current.BoundedTwist) :
    ∃ γ c C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧ 0 < C ∧ ReverseMoment γ c C := by
  obtain ⟨ζ, C, hζ, hC, J, _, h⟩ := Reverse.pieceBound ht
  exact h.exists_reverse ht hζ hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
