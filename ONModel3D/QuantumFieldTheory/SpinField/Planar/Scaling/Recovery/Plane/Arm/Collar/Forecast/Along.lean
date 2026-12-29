module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Error
import Mathlib.Tactic.Linarith

/-! Conditional means of readings converge along any ultrafilter on which
the readings themselves have a magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory
open NonGaussian (betaChi)
open Strong
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Separation.Transfer (Square)
open Recovery.Plane.Contact (sampledInformation)
open Hole (Reading)
open scoped Topology

theorem square_triangle {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {l : Filter ι}
    {F H g : ι → Ξ → ℝ} (hF : ∀ i, MemLp (F i) 2 ρ) (hH : ∀ i, MemLp (H i) 2 ρ)
    (hg : ∀ i, MemLp (g i) 2 ρ)
    (h₁ : Tendsto (fun i => ∫ x, (F i x - H i x)^2 ∂ρ) l (𝓝 0))
    (h₂ : Tendsto (fun i => ∫ x, (H i x - g i x)^2 ∂ρ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, (F i x - g i x)^2 ∂ρ) l (𝓝 0) := by
  have htop := (h₁.add h₂).const_mul (2 : ℝ)
  simp only [add_zero,mul_zero] at htop
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) htop
  have i₁ : Integrable (fun x => (F i x - H i x)^2) ρ := ((hF i).sub (hH i)).integrable_sq
  have i₂ : Integrable (fun x => (H i x - g i x)^2) ρ := ((hH i).sub (hg i)).integrable_sq
  rw [← integral_add i₁ i₂, ← integral_const_mul]
  refine integral_mono ((hF i).sub (hg i)).integrable_sq ((i₁.add i₂).const_mul _) fun x => ?_
  change (F i x - g i x)^2 ≤ 2 * ((F i x - H i x)^2 + (H i x - g i x)^2)
  nlinarith only [sq_nonneg ((F i x - H i x) - (H i x - g i x))]

theorem condExp_contract {Ω : Type*} {m mΩ : MeasurableSpace Ω} {ν : @Measure Ω mΩ}
    [IsFiniteMeasure ν] (hm : m ≤ mΩ) {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, ((ν[f | m]) x - (ν[g | m]) x)^2 ∂ν ≤ ∫ x, (f x - g x)^2 ∂ν := by
  have h := pythagoras hm (hf.sub hg) (MemLp.zero (p := 2) (μ := ν) (ε := ℝ)) stronglyMeasurable_zero
  simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,zero_sub,neg_sq] at h
  have he : ∫ x, ((ν[f | m]) x - (ν[g | m]) x)^2 ∂ν = ∫ x, ((ν[f - g | m]) x)^2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [condExp_sub (hf.integrable one_le_two) (hg.integrable one_le_two) m] with x hx
    rw [hx,Pi.sub_apply]
  rw [he,h]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include r hν hS ha hl hn in
theorem project_along {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (b : ℕ → Reading) {g : Field 2 → ℝ}
    (hg : Measurable[zeroRecord] g) (hb : ∀ φ, |g φ| ≤ 1)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - g (G ξ))^2 ∂ρ) U (𝓝 0))
    {Y : Set ℂ} (hD : Regular ρ ν μ π G a Y) :
    Tendsto (fun i => ∫ ξ, ((ν.toMeasure[(b i).value | sampledInformation (a i) Yᶜ]) (π i ξ) -
      (μ.toMeasure[g | Footprint.J μ (closure Y)ᶜ]) (G ξ))^2 ∂ρ) U (𝓝 0) := by
  let D (i : ℕ) := sampledInformation (a i) Yᶜ
  have hi : MemLp g 2 μ.toMeasure :=
    MemLp.of_bound (hg.mono Scaling.Selection.Letter.Packet.Field.Plane.zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb φ))
  obtain ⟨c,hc⟩ := Action.reading r hν hS ha hl hn (hi.toLp g)
    (mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hg.stronglyMeasurable.aestronglyMeasurable.congr hi.coeFn_toLp.symm))
    (hi.coeFn_toLp.mono fun φ hφ => by rw [hφ]; exact hb φ)
  have hbL (i : ℕ) := Predict.reading_mem ν (b i)
  have hcL (i : ℕ) := Predict.reading_mem ν (c i)
  have heg : ⇑(hi.toLp g) ∘ G =ᵐ[ρ] g ∘ G :=
    r.field.quasiMeasurePreserving.ae_eq_comp hi.coeFn_toLp
  have hcs : Square ρ (fun i => (c i).value ∘ π i) (g ∘ G) := by
    refine ⟨hi.comp_measurePreserving r.field,fun i => (hcL i).comp_measurePreserving (r.mesh i),
      hc.limit.congr fun i => integral_congr_ae ?_⟩
    filter_upwards [heg] with ξ hξ
    rw [hξ]
    rfl
  have hp := hD.project hi hcL hcs
  have hpull (i : ℕ) (f : SpinConfiguration 2 → ℝ) (hf : MemLp f 2 ν.toMeasure) :
      ∫ ξ, (f (π i ξ))^2 ∂ρ = ∫ σ, (f σ)^2 ∂ν.toMeasure := by
    rw [← (r.mesh i).map_eq]
    exact (integral_map (r.mesh i).measurable.aemeasurable
      (by rw [(r.mesh i).map_eq]; exact (hf.integrable_sq).aestronglyMeasurable)).symm
  have hbc : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - (c i).value (π i ξ))^2 ∂ρ) U (𝓝 0) := by
    refine square_triangle (fun i => (hbL i).comp_measurePreserving (r.mesh i))
      (fun _ => hi.comp_measurePreserving r.field)
      (fun i => (hcL i).comp_measurePreserving (r.mesh i)) hlim ?_
    refine (hcs.limit.mono_left hu).congr fun i => integral_congr_ae (.of_forall fun ξ => ?_)
    exact sub_sq_comm _ _
  refine square_triangle (H := fun i ξ => (ν.toMeasure[(c i).value | D i]) (π i ξ))
    (fun i => ((hbL i).condExp one_le_two).comp_measurePreserving (r.mesh i))
    hp.varying (fun _ => hp.fixed) ?_ (hp.limit.mono_left hu)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) hbc
  have h₁ := hpull i (fun σ => (ν.toMeasure[(b i).value | D i]) σ - (ν.toMeasure[(c i).value | D i]) σ)
    (((hbL i).condExp one_le_two).sub ((hcL i).condExp one_le_two))
  have h₂ := hpull i (fun σ => (b i).value σ - (c i).value σ) ((hbL i).sub (hcL i))
  rw [h₁,h₂]
  exact condExp_contract (hD.le i) (hbL i) (hcL i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
