module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Predict.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed.Codes
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero

/-! Every bounded function on a transported exterior record is
realized by thermal readings avoiding that region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics
open Recovery.Block.Refresh (clip clip_bound clip_eq measurable_clip)
open Recovery.Plane.Footprint (J J_le J_mono)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Hole (Reading)
open scoped Topology

export Recovery.Plane.Arm.Collar (Codes omitted exists_codes omitted_subset common_le)
variable {μ : FieldLaw 2}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {β : ℕ → Length.Band}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing}

/-- A bounded function of an exterior record is the limit of readings that
avoid the region, up to a null set of fields. -/
theorem exists_reads (r : Surface.Realization ρ β μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {D : Set ℂ} (hD : Opening.Regular ρ β μ π G a D)
    {F : Field 2 → ℝ} (hF : Measurable[J μ (closure D)ᶜ] F) (bF : ∀ φ, |F φ| ≤ 1) :
    ∃ b f, Reads ρ π G a U D b f ∧ f =ᵐ[μ.toMeasure] F := by
  obtain ⟨b,hb,hlim⟩ := Surface.Plane.Arm.Predict.recover r hS h hD hF bF
  have hi : Integrable F μ.toMeasure :=
    (MemLp.of_bound (hF.mono (J_le μ _) le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (bF φ)) : MemLp F 1 μ.toMeasure).integrable le_rfl
  obtain ⟨w,hw,hFw⟩ := Recovery.Plane.Footprint.Approximation.read_completed hi zeroRecord_le
    (hF.stronglyMeasurable.aestronglyMeasurable.mono (Recovery.Plane.Footprint.J_le_zeroRecord μ _))
  have he : clip ∘ w =ᵐ[μ.toMeasure] F := by
    filter_upwards [hFw] with φ h
    rw [Function.comp_apply,← h]
    exact clip_eq (bF φ)
  refine ⟨b,clip ∘ w,⟨.of_forall hb,measurable_clip.comp hw.measurable,fun _ => clip_bound _,?_⟩,he⟩
  refine (hlim.limit.mono_left hu).congr fun i => integral_congr_ae ?_
  filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp he] with ξ hξ
  rw [show (clip ∘ w) (G ξ) = F (G ξ) from hξ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
