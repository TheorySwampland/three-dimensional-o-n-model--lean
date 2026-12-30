module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Error

/-! A thermal projection converges along any ultrafilter on which
the original readings converge in mean square. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Recovery.Strong
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Separation.Transfer (Square)
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Arm.Collar (condExp_contract square_triangle)
open Recovery.Plane.Arm.Predict (reading_mem)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Length.Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S β a z μ)

include r hS h in
theorem project_along {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (b : ℕ → Reading) {g : Field 2 → ℝ}
    (hg : Measurable[zeroRecord] g) (hb : ∀ φ, |g φ| ≤ 1)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - g (G ξ))^2 ∂ρ) U (𝓝 0))
    {Y : Set ℂ} (hD : Opening.Regular ρ β μ π G a Y) :
    Tendsto (fun i => ∫ ξ, (((XY.freeState (β i)).toMeasure[(b i).value | sampledInformation (a i) Yᶜ]) (π i ξ) -
      (μ.toMeasure[g | Recovery.Plane.Footprint.J μ (closure Y)ᶜ]) (G ξ))^2 ∂ρ) U (𝓝 0) := by
  let D (i : ℕ) := sampledInformation (a i) Yᶜ
  have hi : MemLp g 2 μ.toMeasure :=
    MemLp.of_bound (hg.mono Scaling.Selection.Letter.Packet.Field.Plane.zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb φ))
  obtain ⟨c,hc⟩ := Opening.reading r hS h (hi.toLp g)
    (mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hg.stronglyMeasurable.aestronglyMeasurable.congr hi.coeFn_toLp.symm))
    (hi.coeFn_toLp.mono fun φ hφ => by rw [hφ]; exact hb φ)
  have hbL (i : ℕ) := reading_mem (XY.freeState (β i)) (b i)
  have hcL (i : ℕ) := reading_mem (XY.freeState (β i)) (c i)
  have heg : ⇑(hi.toLp g) ∘ G =ᵐ[ρ] g ∘ G :=
    r.field.quasiMeasurePreserving.ae_eq_comp hi.coeFn_toLp
  have hcs : Square ρ (fun i => (c i).value ∘ π i) (g ∘ G) := by
    refine ⟨hi.comp_measurePreserving r.field,fun i => (hcL i).comp_measurePreserving (r.mesh i),
      hc.limit.congr fun i => integral_congr_ae ?_⟩
    filter_upwards [heg] with ξ hξ
    rw [hξ]
    rfl
  have hp := hD.project hi hcL hcs
  have hpull (i : ℕ) (f : SpinConfiguration 2 → ℝ) (hf : MemLp f 2 (XY.freeState (β i)).toMeasure) :
      ∫ ξ, (f (π i ξ))^2 ∂ρ = ∫ σ, (f σ)^2 ∂(XY.freeState (β i)).toMeasure := by
    rw [← (r.mesh i).map_eq]
    exact (integral_map (r.mesh i).measurable.aemeasurable
      (by rw [(r.mesh i).map_eq]; exact (hf.integrable_sq).aestronglyMeasurable)).symm
  have hbc : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - (c i).value (π i ξ))^2 ∂ρ) U (𝓝 0) := by
    refine square_triangle (fun i => (hbL i).comp_measurePreserving (r.mesh i))
      (fun _ => hi.comp_measurePreserving r.field)
      (fun i => (hcL i).comp_measurePreserving (r.mesh i)) hlim ?_
    refine (hcs.limit.mono_left hu).congr fun i => integral_congr_ae (.of_forall fun ξ => ?_)
    exact sub_sq_comm _ _
  refine square_triangle (H := fun i ξ => ((XY.freeState (β i)).toMeasure[(c i).value | D i]) (π i ξ))
    (fun i => ((hbL i).condExp one_le_two).comp_measurePreserving (r.mesh i))
    hp.varying (fun _ => hp.fixed) ?_ (hp.limit.mono_left hu)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) hbc
  have h₁ := hpull i (fun σ => ((XY.freeState (β i)).toMeasure[(b i).value | D i]) σ - ((XY.freeState (β i)).toMeasure[(c i).value | D i]) σ)
    (((hbL i).condExp one_le_two).sub ((hcL i).condExp one_le_two))
  have h₂ := hpull i (fun σ => (b i).value σ - (c i).value σ) ((hbL i).sub (hcL i))
  rw [h₁,h₂]
  exact condExp_contract (hD.le i) (hbL i) (hcL i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
