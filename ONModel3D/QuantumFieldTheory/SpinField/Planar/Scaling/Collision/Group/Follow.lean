module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Definition

/-! Follow a negative end at x until it meets a positive end in a,
then read a function of the remaining labels and squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open MeasureTheory NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

def follow (q : I → ℝ) (x : I) (a : I → ℕ) (F : (I → ℕ) → (I → ℝ) → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * ∫ t, F (a - Pi.single i 1) (t 0) ∂Marked.law g q x i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
end
