module

public import NonzeroQFT.AngularVolume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Atom

/-! # Joint volume under an orthogonal motion -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory QFTInfra.Foundation Stress
open ConstructiveQFT.Model.Ising3D.ScalingLimit (measurePreserving_rotationConfigEquiv rotationConfigEquiv rotationConfigEquiv_apply)

theorem positions {B : Tensor} (hB : B.transpose * B = 1) {n : ℕ} (F : Config 2 n → ℝ) :
    (∫ x : Config 2 n, F (B.mulVec ∘ x)) = ∫ x, F x :=
  by
    simpa only [rotationConfigEquiv_apply,Function.comp_def] using
      (measurePreserving_rotationConfigEquiv B hB).integral_comp
        (rotationConfigEquiv B hB).toHomeomorph.measurableEmbedding F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
