module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition

/-! The complex XY field uses the same real normalization in both spin components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical

/-- Complex spin coordinate of the real vector field. -/
def magnetic (ω : Field 2) (f : RealTest) : ℂ :=
  (ω (componentTest 0 f) : ℂ) + Complex.I * ω (componentTest 1 f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
