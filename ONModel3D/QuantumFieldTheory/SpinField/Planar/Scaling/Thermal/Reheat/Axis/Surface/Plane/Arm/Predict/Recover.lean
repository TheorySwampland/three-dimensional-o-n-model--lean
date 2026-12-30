module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Recover.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull

/-! Approximate a transported exterior observable by bounded thermal
readings outside the original hole. Choose the accuracy separately
on each row, with squared error at most one over its index plus one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Predict

open Critical Filter MeasureTheory StatisticalMechanics Set
open StatisticalMechanics.PhaseDiagram
open Recovery.Plane.Arm.Collar (square_triangle)
open Recovery.Plane.Arm.Predict (conditional_reading)
open Recovery.Plane.Contact (planePosition sampledInformation)
open Recovery.Plane.Footprint (J_le_zeroRecord)
open Recovery.Plane.Footprint.Approximation (read_completed)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Pull (measurable_value memLp_value)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {β : ℕ → Length.Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing}

/-- A unit real observable of a transported exterior footprint is the
ordinary mean-square limit of finite true-angle tables outside the hole. -/
theorem recover (r : Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    {Y : Set ℂ} (hY : Opening.Regular ρ β μ π G a Y)
    {f : Field 2 → ℝ} (hf : Measurable[Recovery.Plane.Footprint.J μ (closure Y)ᶜ] f) (hb : ∀ φ, |f φ| ≤ 1) :
    ∃ b : ℕ → Reading, (∀ i j, j ∈ (b i).s → planePosition (a i) j.1 ∉ Y) ∧
      Square ρ (fun i ξ => (b i).value (π i ξ)) (f ∘ G) := by
  let _ : IsProbabilityMeasure ρ := ⟨by
    have he := Measure.map_apply (μ := ρ) (r.mesh 0).measurable (s := Set.univ) MeasurableSet.univ
    rw [(r.mesh 0).map_eq,Set.preimage_univ] at he
    simpa only [measure_univ] using he.symm⟩
  have hi : MemLp f 2 μ.toMeasure :=
    MemLp.of_bound (hf.mono hY.limit le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb φ))
  let x := hi.toLp f
  have hm : AEStronglyMeasurable[zeroRecord] f μ.toMeasure :=
    read_completed (hi.integrable one_le_two) zeroRecord_le
      (hf.stronglyMeasurable.aestronglyMeasurable.mono (J_le_zeroRecord μ _))
  have hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hm.congr hi.coeFn_toLp.symm)
  obtain ⟨b,hS₀⟩ := Opening.reading r hS h x hx (hi.coeFn_toLp.mono fun φ hφ => by
    change x φ = f φ at hφ
    rw [hφ]
    exact hb φ)
  have he := r.field.quasiMeasurePreserving.ae_eq_comp hi.coeFn_toLp
  have hS₁ : Square ρ (fun i ξ => (b i).value (π i ξ)) (f ∘ G) := by
    refine ⟨hS₀.fixed.ae_eq he,hS₀.varying,hS₀.limit.congr fun i => ?_⟩
    apply integral_congr_ae
    filter_upwards [he] with ξ hξ
    simp only [Function.comp_apply] at hξ ⊢
    rw [hξ]
  have hSq := hY.project hi (fun i => memLp_value (ν := XY.freeState (β i)) (b i)) hS₁
  rw [condExp_of_stronglyMeasurable hY.limit hf.stronglyMeasurable (hi.integrable one_le_two)] at hSq
  let η (i : ℕ) := 1 / ((i:ℝ)+1)
  have hη (i) : 0 < η i := by unfold η; positivity
  choose c hc he using fun i => conditional_reading (XY.freeState (β i))
    (measurable_value (b i)) (fun σ => (b i).le_one _) (a i) Y (hη i)
  have hv (i) := (memLp_value (ν := XY.freeState (β i)) (c i)).comp_measurePreserving (r.mesh i)
  refine ⟨c,hc,hSq.fixed,hv,square_triangle hv hSq.varying (fun _ => hSq.fixed) ?_ hSq.limit⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := ((memLp_value (ν := XY.freeState (β i)) (c i)).sub
    ((memLp_value (ν := XY.freeState (β i)) (b i)).condExp
      (m := sampledInformation (a i) Yᶜ) one_le_two)).integrable_sq
  specialize he i
  have hmeas := hp.aestronglyMeasurable
  refine le_trans (le_of_eq ?_) he.le
  rw [← (r.mesh i).map_eq] at hmeas ⊢
  exact (integral_map (r.mesh i).measurable.aemeasurable hmeas).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Predict
