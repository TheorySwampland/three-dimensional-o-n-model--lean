module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level

/-! A stationary plane record belongs to both completed half-space
records. Translate each half-space toward the other to cover a strip,
then use strong continuity of the two projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm

open Critical Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Recovery.Strong.Magnetic (info info_le info_mono)
open Recovery.Plane (future past recordSpace planeSpace halfSpace futureSpace)
open scoped Topology ComplexInnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2}

open Projection (upper lower strip)

theorem supported (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) :
    recordSpace Q ≤ halfSpace Q future ⊓ halfSpace Q past := by
  have ht : Tendsto thickness atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : Tendsto (fun n (_ : Fin 3) => thickness n) atTop (𝓝 (0:Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => ht)
  have hm : Tendsto (fun n (_ : Fin 3) => -thickness n) atTop (𝓝 (0:Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => by simpa only [neg_zero,Pi.zero_apply] using ht.neg)
  have hu := Recovery.Plane.Level.translated (stationary hS hQ) (U := future)
    (D := fun n => upper normal (0 - thickness n)) hm (by
      intro n y
      simp only [future,upper,Set.mem_ofPred_eq,normal,Pi.sub_apply]
      constructor <;> intro h <;> linarith only [h])
  have hl := Recovery.Plane.Level.translated (stationary hS hQ) (U := past)
    (D := fun n => lower normal (0 + thickness n)) hp (by
      intro n y
      simp only [past,lower,Set.mem_ofPred_eq,normal,Pi.sub_apply]
      constructor <;> intro h <;> linarith only [h])
  intro x hx
  have he : AEStronglyMeasurable[zeroRecord] x Q.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hx
  have hd (n : ℕ) : zeroRecord ≤ info (strip normal 0 (thickness n)) := iInf_le _ n
  exact ⟨mem_lpMeas_iff_aestronglyMeasurable.mpr (hu.recover (fun _ => info_le _)
      (fun n => (hd n).trans (info_mono Set.inter_subset_left)) he (Lp.memLp x)),
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hl.recover (fun _ => info_le _)
      (fun n => (hd n).trans (info_mono Set.inter_subset_right)) he (Lp.memLp x))⟩

theorem support_future (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) :
    planeSpace Q ≤ futureSpace Q :=
  UniqueCFT.Entropy.Kosaki.complex_lpMeas_le ((supported hS hQ).trans inf_le_left)

theorem support_past (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) :
    planeSpace Q ≤ lpMeas ℂ ℂ (info past) 2 Q.toMeasure :=
  UniqueCFT.Entropy.Kosaki.complex_lpMeas_le ((supported hS hQ).trans inf_le_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end
