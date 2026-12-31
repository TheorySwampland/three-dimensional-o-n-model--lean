module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Bit

/-! Reversing all spin components negates the field, preserves its limiting law and leaves the time-zero record invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Strong.Magnetic (info evaluate)
open Recovery.Strong.Mesh (field)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {Q : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

def antipode : Field 2 ≃ᵐ Field 2 where
  toFun w := -w
  invFun w := -w
  left_inv := neg_neg
  right_inv := neg_neg
  measurable_toFun := continuous_neg.measurable
  measurable_invFun := continuous_neg.measurable

theorem field_map (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (σ : SpinConfiguration 2) :
    field S z a (reversal σ) = antipode (field S z a σ) := by
  have h := ((lattice_scaled hS z) a).2
  apply ContinuousLinearMap.ext
  intro f
  refine (h _ f).unique ((h σ f).neg.congr_fun ?_)
  intro i
  change _ * ⟪_,-(σ i).val⟫_ℝ = -(_ * ⟪_,(σ i).val⟫_ℝ)
  rw [inner_neg_right,mul_neg]

theorem record : @Measurable _ _ zeroRecord zeroRecord antipode := by
  have hinfo (D : Set (Point 2)) : @Measurable _ _ (info D) (info D) antipode := by
    unfold info
    apply measurable_comap_iff.mpr
    let _ : MeasurableSpace (Field 2) := info D
    refine Measurable.of_eval fun f => ?_
    exact (evaluate f.property.1 f.property.2).neg
  intro D hD
  change MeasurableSet[⨅ n, info (Selection.Letter.Packet.Field.Plane.Projection.strip
    Selection.Letter.Packet.Field.Plane.normal 0 (Selection.Letter.Packet.Field.Plane.thickness n))] D at hD
  exact MeasurableSpace.measurableSet_iInf.mpr fun n =>
    hinfo _ (MeasurableSpace.measurableSet_iInf.mp hD n)

theorem keeps (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q)) : Keeps Q antipode := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  have h : Q.map (fun w => w.comp R) = Q :=
    Collision.orthogonal_of_tendsto hl (fun n => Collision.orthogonal_law hν hS z (a n)) U
  have he : (fun w : Field 2 => w.comp R) = antipode := by
    funext w
    apply ContinuousLinearMap.ext
    intro f
    exact map_neg w f
  rw [he] at h
  exact ⟨⟨antipode.measurable,congrArg ProbabilityMeasure.toMeasure h⟩,record,record⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
end
