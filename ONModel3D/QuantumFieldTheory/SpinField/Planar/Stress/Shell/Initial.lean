module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template

/-!
# The initial wall of the six-pair stencil

Only the prediction at radius 16R occurs in this condition. The
observable itself has support of radius R.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Uniform cubic normalization at the first wall. -/
def Initial (Δ B : ℝ) (z : Spacing → Spacing) (c : Part) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ R : ℕ+ in atTop,
    ((16 * R.val : ℕ) : ℝ) ^ 3 * prediction (template Δ B z R (polarization c)) (16 * R.val) ≤ A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
