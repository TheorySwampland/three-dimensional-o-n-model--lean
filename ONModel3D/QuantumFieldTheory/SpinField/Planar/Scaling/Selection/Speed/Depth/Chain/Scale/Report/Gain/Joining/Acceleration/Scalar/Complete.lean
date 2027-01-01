module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Embed
public import Mathlib.Topology.UniformSpace.Equiv

/-! Completeness follows from the two real coordinates. The
real form is exactly the kernel of the imaginary projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 850000 in
def split (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Hull E ≃ᵤ E × E where
  toFun z := (real E z,imag E z)
  invFun x := pair x.1 x.2
  left_inv := restore
  right_inv x := Prod.ext (re_pair ..) (im_pair ..)
  uniformContinuous_toFun := by
    let T := (real E).prod (imag E)
    exact uniformContinuous_of_continuousAt_zero T T.continuous.continuousAt
  uniformContinuous_invFun := by
    have he : (fun x : E × E => pair x.1 x.2) = ⇑((embed E).coprod (I • embed E)) :=
      funext fun _ => (parts _ _).symm
    rw [he]
    exact ((embed E).coprod (I • embed E)).lipschitzWith.uniformContinuous

instance complete [CompleteSpace E] : CompleteSpace (Hull E) :=
  (split E).completeSpace_iff.mpr inferInstance

theorem real_isometry : Isometry (embed E) :=
  AddMonoidHomClass.isometry_of_norm (embed E) embed_norm

theorem range_eq : Set.range (embed E) = {z : Hull E | imag E z = 0} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact imag_embed x
  intro h
  change imag E z = 0 at h
  refine ⟨real E z,?_⟩
  have he := decompose z
  rwa [h,map_zero,smul_zero,add_zero] at he

theorem closed_range : IsClosed (Set.range (embed E)) := by
  rw [range_eq]
  exact isClosed_eq (imag E).continuous continuous_const


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
