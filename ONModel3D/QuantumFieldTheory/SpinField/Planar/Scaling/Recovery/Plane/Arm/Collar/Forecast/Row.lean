module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Recover.Digit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Outside
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! On a fixed lattice row the finite forecasts of a reading, given all
digits outside a region, approach its conditional expectation on the
infinite law. The region or its complement is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator
open Scaling.Equator.Plane (Bit data sample block layer mem_block block_mono)
open Scaling.Equator.Loop.Time.Light (Index Patch)
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Recovery.Plane.Contact (planePosition sampledInformation)
open Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology

local notation "Pat" => UniqueCFT.Entropy.Pattern
local notation "Config" => SpinConfiguration 2

/-- The finite conditional mean given all digits outside a region. -/
def predicted (a : ℕ → Spacing) (D : Set ℂ) (f : Law.FunctionSpace) : Law.FunctionSpace :=
  fun p w => Hole.Forecast.forecast (data (sample p.2.1)) (Law.bits_le a D p) (f p)
    (rest (Law.bits a D p) w)

abbrev expected (ν : ProbabilityMeasure Config) (a : Spacing) (D : Set ℂ) (b : Reading) :=
  ν.toMeasure[b.value | sampledInformation a Dᶜ]

def waves (b : Reading) : Law.FunctionSpace := fun p => b.wave p

def loss (a : ℕ → Spacing) (D : Set ℂ) (b : Reading) (p : Index) : ℝ :=
  ∑ w : Law.Words p, Law.mass p w * (b.wave p w - predicted a D (waves b) p w)^2

theorem wave_outside (a : ℕ → Spacing) (D : Set ℂ) (c : Reading) (p : Index)
    (hc : ∀ k ∈ c.s, planePosition (a p.1) k.1 ∉ D) :
    ∃ g : Pat (Patch.total p \ Law.bits a D p) → ℝ, (∀ x, |g x| ≤ 1) ∧
      ∀ w, c.wave p w = g (rest (Law.bits a D p) w) := by
  by_cases h : c.s ⊆ Patch.total p
  · have h' : c.s ⊆ Patch.total p \ Law.bits a D p := fun k hk =>
      Finset.mem_sdiff.mpr ⟨h hk,fun hb => hc k hk ((Law.mem_bits a D p k).mp hb).2⟩
    refine ⟨c.f ∘ restrictBits h',fun _ => c.le_one _,fun w => ?_⟩
    rw [Reading.wave,dite_eq_left h]
    rfl
  · exact ⟨fun _ => 0,fun _ => by simp,fun w => by rw [Reading.wave,dite_eq_right h]⟩

theorem loss_add (a : ℕ → Spacing) (D : Set ℂ) (b c : Reading) (p : Index)
    (hc : ∀ k ∈ c.s, planePosition (a p.1) k.1 ∉ D) :
    (∑ w : Law.Words p, Law.mass p w * (b.wave p w - c.wave p w)^2) = loss a D b p +
      ∑ w : Law.Words p, Law.mass p w * (predicted a D (waves b) p w - c.wave p w)^2 := by
  obtain ⟨g,_,hg⟩ := wave_outside a D c p hc
  simp only [hg]
  exact Predict.variance (data (sample p.2.1)) (Law.bits_le a D p) (b.wave p) g

theorem outside_measurable (a : Spacing) (D : Set ℂ) (c : Reading)
    (hc : ∀ k ∈ c.s, planePosition a k.1 ∉ D) :
    Measurable[sampledInformation a Dᶜ] c.value := by
  have h := Predict.readable (A := planePosition a ⁻¹' Dᶜ) (b := c) hc
  rwa [Scaling.Equator.Contact.Outer.Entry.seen_eq_information] at h

theorem record_le (a : Spacing) (D : Set ℂ) :
    sampledInformation a D ≤ (inferInstance : MeasurableSpace Config) := by
  unfold sampledInformation
  rw [← Scaling.Equator.Contact.Outer.Entry.seen_eq_information]
  exact Scaling.Equator.Contact.Outer.Entry.Reveal.seen_le _

theorem distance_add (ν : ProbabilityMeasure Config) (a : Spacing) (D : Set ℂ) (b c : Reading)
    (hc : ∀ k ∈ c.s, planePosition a k.1 ∉ D) :
    ‖b.lattice ν - c.lattice ν‖^2 =
      ∫ σ, (b.value σ - expected ν a D b σ)^2 ∂ν.toMeasure +
        ∫ σ, (c.value σ - expected ν a D b σ)^2 ∂ν.toMeasure := by
  rw [Reading.norm_sub_lattice_sq]
  exact pythagoras (record_le a Dᶜ) (Predict.reading_mem ν b) (Predict.reading_mem ν c)
    (outside_measurable a D c hc).stronglyMeasurable

theorem sites_finite (a : Spacing) {D : Set ℂ} (hD : Bornology.IsBounded D) :
    ∃ A : Finset Sweep.Site, ∀ x, x ∈ A ↔ planePosition a x ∈ D := by
  classical
  obtain ⟨R,hR⟩ := hD.subset_ball 0
  let t : ℕ → ℝ := fun _ => -Real.log a.val
  have he : ∀ i : ℕ, ((fun _ => a) i : Spacing).val = (Real.exp (t i))⁻¹ := fun _ => by
    simp only [t, Real.exp_neg, Real.exp_log a.property, inv_inv]
  have hB : Sweep.Window (Metric.ball (0:ℂ) R) := ⟨Metric.isOpen_ball.measurableSet,Metric.isBounded_ball⟩
  refine ⟨(Scaling.Equator.Contact.Outer.sites t
    Scaling.Equator.Contact.Outer.Multiply.alignedPose (Metric.ball 0 R) 0).filter
      fun x => planePosition a x ∈ D,fun x => ?_⟩
  rw [Finset.mem_filter,
    Scaling.Recovery.Plane.Arm.Exhaust.mem_aligned (a := fun _ => a) he hB 0 x]
  exact ⟨fun h => h.2,fun h => ⟨hR h,h⟩⟩

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

include hν in
theorem lower_finite (a : ℕ → Spacing) (D : Set ℂ) (i : ℕ) (b : Reading) {A : Finset Sweep.Site}
    (hA : ∀ x, x ∈ A ↔ planePosition (a i) x ∈ D) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ nk in atTop.curry atTop,
      ∫ σ, (b.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure - η ≤ loss a D b (i,nk) := by
  let L := ∫ σ, (b.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure
  change ∀ᶠ nk in atTop.curry atTop, L - η ≤ loss a D b (i,nk)
  by_contra hn
  rw [eventually_curry_iff,not_eventually] at hn
  obtain ⟨t,ht,hd⟩ := Hole.Outside.exists_reading hν i A b (half_pos hη) (δ := L - η) (by
    intro n₀
    obtain ⟨n,hn₁,hAn,hn₂⟩ := (hn.and_eventually
      ((Plane.Limit.eventually_layer A).and (eventually_ge_atTop n₀))).exists
    refine ⟨n,hn₂,fun k₀ => ?_⟩
    obtain ⟨k,hk,hk₀⟩ := ((not_eventually.mp hn₁).and_eventually (eventually_ge_atTop k₀)).exists
    refine ⟨k,hk₀,?_⟩
    have hb : Law.bits a D (i,n,k) = block k A := by
      ext x
      rw [Law.mem_bits,Patch.total,mem_block,mem_block,hA]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hAn ((hA _).mpr h.1),h.2⟩,h.1⟩⟩
    have hmain : ∃ g : Pat (Patch.total (i,n,k) \ Law.bits a D (i,n,k)) → ℝ, (∀ x, |g x| ≤ 1) ∧
        (∑ w : Pat (Patch.total (i,n,k)), UniqueCFT.Entropy.weight (data (sample n)) w *
          (b.wave (i,n,k) w - g (rest (Law.bits a D (i,n,k)) w))^2) ≤ L - η :=
      ⟨_,Hole.Forecast.forecast_le (data (sample n)) (Law.bits_le a D (i,n,k)) (b.abs_wave_le_one _),
        (not_le.mp hk).le⟩
    rwa [hb] at hmain)
  have h := distance_add ν (a i) D b t (fun k hk hp => ht k hk ((hA _).mpr hp))
  have h₀ : 0 ≤ ∫ σ, (t.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  change _ = L + _ at h
  linarith only [h,h₀,hd,hη]

include hν in
theorem lower_cofinite (a : ℕ → Spacing) (D : Set ℂ) (i : ℕ) (b : Reading) {C : Finset Sweep.Site}
    (hC : ∀ x, x ∈ C ↔ planePosition (a i) x ∉ D) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ nk in atTop.curry atTop,
      ∫ σ, (b.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure - η ≤ loss a D b (i,nk) := by
  classical
  let M := C ∪ b.s.image Prod.fst
  rw [eventually_curry_iff]
  filter_upwards [Plane.Limit.eventually_layer M,Hole.Volume.eventually_digits hν M hη] with n hM hd
  have er : ∀ᶠ k : ℕ in atTop, b.s ⊆ block k M := by
    refine (eventually_all_finset b.s).mpr fun x hx => ?_
    filter_upwards [eventually_gt_atTop x.2] with k hk
    exact mem_block.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx),hk⟩
  filter_upwards [er] with k hk
  have hb : Patch.total (i,n,k) \ Law.bits a D (i,n,k) = block k C := by
    ext x
    rw [Finset.mem_sdiff,Law.mem_bits,Patch.total,mem_block,mem_block,hC]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨fun hD => hn ⟨h,hD⟩,h.2⟩
    · rintro ⟨h,hx⟩
      exact ⟨⟨hM (Finset.mem_union_left _ ((hC _).mpr h)),hx⟩,fun hn => h hn.2⟩
  have hmain : ∀ (T : Finset Bit) (hT : T ⊆ Patch.total (i,n,k)), T = block k C →
      ∀ g : Pat T → ℝ, (∀ x, |g x| ≤ 1) →
      ∫ σ, (b.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure - η ≤
        ∑ w : Pat (Patch.total (i,n,k)), UniqueCFT.Entropy.weight (data (sample n)) w *
          (b.wave (i,n,k) w - g (restrictBits hT w))^2 := by
    rintro T hT rfl g hg
    have hs : block k C ⊆ block k M := block_mono le_rfl Finset.subset_union_left
    have hm : block k M ⊆ Patch.total (i,n,k) := block_mono le_rfl hM
    let t : Reading := ⟨block k C,g,hg⟩
    have he := distance_add ν (a i) D b t (fun x hx => (hC _).mp (mem_block.mp hx).1)
    have h₀ : 0 ≤ ∫ σ, (t.value σ - expected ν (a i) D b σ)^2 ∂ν.toMeasure :=
      integral_nonneg fun _ => sq_nonneg _
    have hsum := Hole.Outside.sum_digitLoss ν hk hs b.f g
    have hlim := (abs_le.mp (hd k _ (Hole.Outside.digitLoss_le_four hk hs b.le_one hg))).1
    have hr := Hole.Entropy.sum_weight_mul_restrict (data (sample n)) hm
      (Hole.Outside.digitLoss hk hs b.f g)
    have hw : (∑ w : Pat (Patch.total (i,n,k)), UniqueCFT.Entropy.weight (data (sample n)) w *
          (b.wave (i,n,k) w - g (restrictBits hT w))^2) =
        ∑ v : Pat (block k M), UniqueCFT.Entropy.weight (data (sample n)) v *
          Hole.Outside.digitLoss hk hs b.f g v := by
      rw [← hr]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Reading.wave,dite_eq_left (hk.trans hm)]
      rfl
    rw [hw]
    rw [Reading.norm_sub_lattice_sq] at he
    have hsum' : _ = ∫ σ, (b.value σ - t.value σ)^2 ∂ν.toMeasure := hsum
    linarith only [he,h₀,hsum',hlim]
  exact hmain _ Finset.sdiff_subset hb _
    (Hole.Forecast.forecast_le (data (sample n)) (Law.bits_le a D (i,n,k)) (b.abs_wave_le_one _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
