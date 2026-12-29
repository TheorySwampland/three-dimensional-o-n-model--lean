module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Closed

/-! # Vacuum component

The vacuum need only be normalized when interpreting this map
as an orthogonal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def line (Ω : H) : H →L[ℝ] H :=
  (innerSL ℝ Ω).smulRight Ω

theorem line_apply (Ω x : H) : line Ω x = ⟪Ω,x⟫_ℝ • Ω := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double
end
