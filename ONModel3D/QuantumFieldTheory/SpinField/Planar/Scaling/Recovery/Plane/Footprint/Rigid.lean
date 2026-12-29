module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Rigid
import Mathlib.Topology.MetricSpace.IsometricSMul

/-! A rigid motion preserving the time-zero plane transports its footprints
under the common action on the two spin components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint

open MeasureTheory Set QFTInfra.Foundation Critical NonGaussian Scaling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)
open Recovery.Strong.Magnetic (info evaluate)
open Recovery.Smooth.Exterior.Ball (motion preserves)
open Scaling.Transformation.Similarity (rigid rigid_apply rigid_compact)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {Q : Matrix (Fin 3) (Fin 3) ℝ} {b : Point 2}

private theorem motion_info (hQ : Q.transpose * Q = 1) (F : Point 2 ≃ₜ Point 2)
    (hF : ∀ x, F x = Q.mulVec x+b) (U : Set (Point 2)) :
    Measurable[info (F ⁻¹' U),info U] (motion Q hQ b) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (F ⁻¹' U)
  refine Measurable.of_eval fun f => ?_
  change Measurable (fun ω : Field 2 => ω (rigid Q hQ b f.val))
  refine evaluate (rigid_compact Q hQ b f.property.1) ?_
  have he : ⇑(rigid Q hQ b f.val) = f.val ∘ F := by
    funext x
    rw [rigid_apply,Function.comp_apply,hF]
  rw [he]
  exact (tsupport_comp_subset_preimage ⇑f.val F.continuous).trans (preimage_mono f.property.2)

private theorem inverse_motion (hQ : Q.transpose * Q = 1) (hQt : Q.transpose.transpose * Q.transpose = 1)
    (F : Point 2 ≃ₜ Point 2) (hF : ∀ x, F x = Q.mulVec x+b)
    (hG : ∀ x, F.symm x = Q.transpose.mulVec x + -(Q.transpose.mulVec b)) (ω : Field 2) :
    motion Q.transpose hQt (-(Q.transpose.mulVec b)) (motion Q hQ b ω) = ω ∧
      motion Q hQ b (motion Q.transpose hQt (-(Q.transpose.mulVec b)) ω) = ω := by
  constructor <;> apply ContinuousLinearMap.ext <;> intro f <;> apply congrArg ω <;> apply SchwartzMap.ext
  · intro x
    change rigid Q hQ b (rigid Q.transpose hQt (-(Q.transpose.mulVec b)) f) x = f x
    rw [rigid_apply,rigid_apply,← hG,← hF,F.symm_apply_apply]
  · intro x
    change rigid Q.transpose hQt (-(Q.transpose.mulVec b)) (rigid Q hQ b f) x = f x
    rw [rigid_apply,rigid_apply,← hF,← hG,F.apply_symm_apply]

/-- A spatially compatible rigid motion on a cluster law gives equality of its transported records. -/
theorem rigid_J (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) (hQ : Q.transpose * Q = 1) (g : ℂ ≃ᵢ ℂ)
    (h : ∀ z, Q.mulVec (planeLift z)+b = planeLift (g z)) (E : Set ℂ) :
    (J μ E).comap (motion Q hQ b) = J μ (g ⁻¹' E) := by
  let A := rotationPointEquiv Q hQ
  let B := IsometryEquiv.addRight b
  let F := A.toHomeomorph.trans B.toHomeomorph
  have hF (x : Point 2) : F x = Q.mulVec x+b := rfl
  have hG (x : Point 2) : F.symm x = Q.transpose.mulVec x + -(Q.transpose.mulVec b) := by
    change Q.transpose.mulVec (x-b) = _
    rw [Matrix.mulVec_sub,sub_eq_add_neg]
  have hQt : Q.transpose.transpose * Q.transpose = 1 := by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hQ
  let φ : Field 2 ≃ Field 2 :=
    ⟨motion Q hQ b,motion Q.transpose hQt (-(Q.transpose.mulVec b)),
      fun ω => (inverse_motion hQ hQt F hF hG ω).1,
      fun ω => (inverse_motion hQ hQt F hF hG ω).2⟩
  exact comap_J_eq (F := F) (g := g) (φ := φ)
    (B.isometry.uniformContinuous.comp A.toContinuousLinearMap.uniformContinuous)
    (A.symm.toContinuousLinearMap.uniformContinuous.comp B.symm.isometry.uniformContinuous)
    (fun z => (hF (planeLift z)).trans (h z)) (motion_info hQ F hF) (motion_info hQt F.symm hG)
    (preserves hν hS hp hμ hQ b)
    (preserves hν hS hp hμ hQt (-(Q.transpose.mulVec b))) E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint
end
