module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Record
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! An internal change of spin coordinates transports the time-zero record and the same mesh coupling. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Recovery.Strong.Magnetic (info evaluate)
open Recovery.Strong.Mesh (field)
open Selection.Letter.Packet.Field.Plane (zeroRecord normal thickness)
open Selection.Letter.Packet.Field.Plane.Projection (strip record)
open Uniqueness.Rank.Radial.Spin (push)
open scoped InnerProductSpace

/-- Pull a field back by the orthogonal transformation of its spin tests. -/
@[expose] def fieldRotate (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (ω : Field 2) : Field 2 :=
  ω.comp (push U)

theorem fieldRotate_apply (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (ω : Field 2) (f : SpinTest 2) :
    fieldRotate U ω f = ω (push U f) := rfl

theorem continuous_fieldRotate (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) : Continuous (fieldRotate U) :=
  ((push U).precomp ℝ).continuous

theorem fieldRotate_preserving {Q : FieldLaw 2} (hQ : OrthogonalLaw Q)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    MeasurePreserving (fieldRotate U) Q.toMeasure Q.toMeasure := by
  refine ⟨(continuous_fieldRotate U).measurable,?_⟩
  rw [← ProbabilityMeasure.toMeasure_map]
  exact congrArg ProbabilityMeasure.toMeasure (hQ U)

theorem fieldRotate_info (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (D : Set (Point 2)) :
    @Measurable _ _ (info D) (info D) (fieldRotate U) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info D
  refine Measurable.of_eval fun f => ?_
  have hs : tsupport ⇑(push U f.val) ⊆ tsupport ⇑f.val :=
    tsupport_comp_subset (g := U) (map_zero _) f.val
  exact evaluate (f := push U f.val)
    (f.property.1.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans f.property.2)

theorem fieldRotate_zeroRecord (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    @Measurable _ _ zeroRecord zeroRecord (fieldRotate U) := by
  intro D hD
  change MeasurableSet[record normal 0 thickness] D at hD
  unfold record at hD
  change MeasurableSet[⨅ n, info (strip normal 0 (thickness n))] (fieldRotate U ⁻¹' D)
  exact MeasurableSpace.measurableSet_iInf.mpr fun n =>
    fieldRotate_info U (strip normal 0 (thickness n)) (MeasurableSpace.measurableSet_iInf.mp hD n)

/-- Move a chosen spin label into the original first-component trace. -/
@[expose] def frame (i : Fin (2 : ℕ+)) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)

theorem frame_component (i : Fin (2 : ℕ+)) (F : RealTest) :
    push (frame i) (componentTest 0 F) = componentTest (N := 2) i F := by
  apply SchwartzMap.ext
  intro x
  change frame i (F x • EuclideanSpace.single 0 1) = F x • EuclideanSpace.single i 1
  rw [map_smul,frame,EuclideanSpace.piLpCongrLeft_single,Equiv.swap_apply_left]

theorem mesh_rotate {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : SpinConfiguration 2) :
    field S z a (rotate U.symm σ) = fieldRotate U (field S z a σ) := by
  have h := lattice_scaled hS z a
  apply ContinuousLinearMap.ext
  intro f
  apply (h.2 (rotate U.symm σ) f).unique
  refine (h.2 σ (push U f)).congr_fun ?_
  intro x
  have he (p) : push U f p = U (f p) := rfl
  rw [he,U.inner_map_eq_flip]
  rfl

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {S : LatticeFamily}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {a : ℕ → Spacing} {z : Spacing → Spacing}

theorem realization_rotate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ho : OrthogonalLaw Q) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (r : Recovery.Plane.Realization ρ ν.toMeasure Q π G (fun n => field S z (a n))) :
    Recovery.Plane.Realization ρ ν.toMeasure Q (fun n => rotate U.symm ∘ π n)
      (fieldRotate U ∘ G) (fun n => field S z (a n)) := by
  refine ⟨fun n => ((Mesh.input_of_free hν).symmetric U.symm).comp (r.mesh n),
    (fieldRotate_preserving ho U).comp r.field,r.measurable,?_⟩
  intro f
  simpa only [Function.comp_apply,mesh_rotate hS,fieldRotate_apply] using r.limit (push U f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color
end
