module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Pull back real windows by the inverse orthogonal motion.
Both the puncture and the strict radius of the unit ball are preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical QFTInfra.Foundation Stress
open Stress.Shear.Net
open Stress.Multiple.Expansion.Window (Block)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)
open Matrix

variable {B : Tensor} (hB : B.transpose * B = 1)

def twist (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (rotationPointEquiv B.transpose (Law.transpose_orthogonal B hB)) f

theorem twist_apply (f : RealTest) (x : Point 2) : twist hB f x = f (B.transpose.mulVec x) :=
  rfl

theorem twist_image (f : RealTest) (x : Point 2) : twist hB f (B.mulVec x) = f x := by
  rw [twist_apply,Matrix.mulVec_mulVec,hB,Matrix.one_mulVec]

theorem twist_support (f : RealTest) :
    tsupport ⇑(twist hB f) ⊆ B.transpose.mulVec ⁻¹' tsupport ⇑f :=
  tsupport_comp_subset_preimage ⇑f (rotationPointEquiv B.transpose
    (Law.transpose_orthogonal B hB)).continuous

theorem twist_interior {a : Block} (ha : Window.Interior a) :
    Window.Interior (a.map (twist hB)) := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i y hy => ?_⟩
  · exact (ha.1 i).1.comp_homeomorph
      (rotationPointEquiv B.transpose (Law.transpose_orthogonal B hB)).toHomeomorph
  · intro hz
    have ht := twist_support hB (a.f i) hz
    exact (ha.1 i).2 (show (0 : Point 2) ∈ tsupport ⇑(a.f i) from
      (Matrix.mulVec_zero B.transpose) ▸ (show B.transpose.mulVec 0 ∈ tsupport ⇑(a.f i) from ht))
  have hr := ha.2 i _ (twist_support hB (a.f i) hy)
  rwa [Geometry.radius_mulVec (Law.transpose_orthogonal B hB)] at hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
