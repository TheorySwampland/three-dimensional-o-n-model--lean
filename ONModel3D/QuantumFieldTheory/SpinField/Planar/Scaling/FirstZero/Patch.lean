module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator

/-! Nonnegative increments in a fixed open region and the action of
dilations on the sources, including the three-dimensional volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical QFTInfra.Foundation

def patch (D : Set (Point 2)) (A : Source) (ε : ℝ) : Set Source :=
  {C | ∃ B : Source, SupportedIn D B ∧ size B < ε ∧ C = A + B}

def rescale (r : Spacing) (A : Source) : Source :=
  fun i => r.val ^ 3 • Dilation.probe r (A i)

theorem rescale_apply (r : Spacing) (A : Source) (i : Fin 2) (x : Point 2) :
    rescale r A i x = r.val ^ 3 * A i (r.val • x) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end
