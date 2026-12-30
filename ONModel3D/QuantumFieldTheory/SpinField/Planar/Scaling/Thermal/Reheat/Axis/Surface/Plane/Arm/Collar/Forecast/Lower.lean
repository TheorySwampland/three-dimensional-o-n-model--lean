module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Outside
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Outside
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! Lower bounds on prediction loss at the actual row temperature.
A finite missing region uses the digit tail, while a finite
observed region needs only convergence of the observed law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator
open Equator.Plane (Bit data block layer mem_block block_mono)
open Equator.Loop.Time.Light (Index Patch)
open Equator.Loop.Time.Light.Wave (rest restrictBits)
open Recovery.Plane.Contact (planePosition sampledInformation)
open Recovery.Plane.Hole (Reading)
open StatisticalMechanics.PhaseDiagram
open scoped Topology

local notation "Pat" => UniqueCFT.Entropy.Pattern
local notation "Config" => SpinConfiguration 2

variable (β : ℕ → Length.Band)

theorem lower_finite (a : ℕ → Spacing) (D : Set ℂ) (i : ℕ) (b : Reading) {A : Finset Sweep.Site}
    (hA : ∀ x, x ∈ A ↔ planePosition (a i) x ∈ D) {η : ℝ} (hη : 0 < η)
    (htight : Opening.Buffer.Tail (β i) A ((η/2 / 32)^2)) :
    ∀ᶠ nk in atTop.curry atTop,
      ∫ σ, (b.value σ - expected (XY.freeState (β i)) (a i) D b σ)^2 ∂(XY.freeState (β i)).toMeasure - η ≤ loss β a D b (i,nk) := by
  let L := ∫ σ, (b.value σ - expected (XY.freeState (β i)) (a i) D b σ)^2 ∂(XY.freeState (β i)).toMeasure
  change ∀ᶠ nk in atTop.curry atTop, L - η ≤ loss β a D b (i,nk)
  by_contra hn
  rw [eventually_curry_iff,not_eventually] at hn
  obtain ⟨t,ht,hd⟩ := Opening.Buffer.outside (β i) i A b (half_pos hη) htight (δ := L - η) (by
    intro n₀
    obtain ⟨n,hn₁,hAn,hn₂⟩ := (hn.and_eventually
      ((Equator.Plane.Limit.eventually_layer A).and (eventually_ge_atTop n₀))).exists
    refine ⟨n,hn₂,fun k₀ => ?_⟩
    obtain ⟨k,hk,hk₀⟩ := ((not_eventually.mp hn₁).and_eventually (eventually_ge_atTop k₀)).exists
    refine ⟨k,hk₀,?_⟩
    have hb : Law.bits a D (i,n,k) = block k A := by
      ext x
      rw [Law.mem_bits,Patch.total,mem_block,mem_block,hA]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hAn ((hA _).mpr h.1),h.2⟩,h.1⟩⟩
    have hmain : ∃ g : Pat (Patch.total (i,n,k) \ Law.bits a D (i,n,k)) → ℝ, (∀ x, |g x| ≤ 1) ∧
        (∑ w : Pat (Patch.total (i,n,k)), UniqueCFT.Entropy.weight (data (Surface.sample (β i) n)) w *
          (b.wave (i,n,k) w - g (rest (Law.bits a D (i,n,k)) w))^2) ≤ L - η :=
      ⟨_,Recovery.Plane.Hole.Forecast.forecast_le (data (Surface.sample (β i) n)) (Law.bits_le a D (i,n,k)) (b.abs_wave_le_one _),
        (not_le.mp hk).le⟩
    rwa [hb] at hmain)
  have h := distance_add (XY.freeState (β i)) (a i) D b t (fun k hk hp => ht k hk ((hA _).mpr hp))
  have h₀ : 0 ≤ ∫ σ, (t.value σ - expected (XY.freeState (β i)) (a i) D b σ)^2 ∂(XY.freeState (β i)).toMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  change _ = L + _ at h
  linarith only [h,h₀,hd,hη]

theorem lower_cofinite (a : ℕ → Spacing) (D : Set ℂ) (i : ℕ) (b : Reading) {C : Finset Sweep.Site}
    (hC : ∀ x, x ∈ C ↔ planePosition (a i) x ∉ D) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ nk in atTop.curry atTop,
      ∫ σ, (b.value σ - expected (XY.freeState (β i)) (a i) D b σ)^2 ∂(XY.freeState (β i)).toMeasure - η ≤ loss β a D b (i,nk) := by
  classical
  let M := C ∪ b.s.image Prod.fst
  rw [eventually_curry_iff]
  filter_upwards [Equator.Plane.Limit.eventually_layer M,Opening.Buffer.eventually_digits (β i) M hη] with n hM hd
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
      ∫ σ, (b.value σ - expected (XY.freeState (β i)) (a i) D b σ)^2 ∂(XY.freeState (β i)).toMeasure - η ≤
        ∑ w : Pat (Patch.total (i,n,k)), UniqueCFT.Entropy.weight (data (Surface.sample (β i) n)) w *
          (b.wave (i,n,k) w - g (restrictBits hT w))^2 := by
    rintro T hT rfl g hg
    have hs : block k C ⊆ block k M := block_mono le_rfl Finset.subset_union_left
    have hm : block k M ⊆ Patch.total (i,n,k) := block_mono le_rfl hM
    let t : Reading := ⟨block k C,g,hg⟩
    have he := distance_add (XY.freeState (β i)) (a i) D b t (fun x hx => (hC _).mp (mem_block.mp hx).1)
    have h₀ : 0 ≤ ∫ σ, (t.value σ - expected (XY.freeState (β i)) (a i) D b σ)^2 ∂(XY.freeState (β i)).toMeasure :=
      integral_nonneg fun _ => sq_nonneg _
    have hsum := Recovery.Plane.Hole.Outside.sum_digitLoss (XY.freeState (β i)) hk hs b.f g
    have hlim := (abs_le.mp (hd k _ (Recovery.Plane.Hole.Outside.digitLoss_le_four hk hs b.le_one hg))).1
    have hr := Recovery.Plane.Hole.Entropy.sum_weight_mul_restrict (data (Surface.sample (β i) n)) hm
      (Recovery.Plane.Hole.Outside.digitLoss hk hs b.f g)
    have hw : (∑ w : Pat (Patch.total (i,n,k)), UniqueCFT.Entropy.weight (data (Surface.sample (β i) n)) w *
          (b.wave (i,n,k) w - g (restrictBits hT w))^2) =
        ∑ v : Pat (block k M), UniqueCFT.Entropy.weight (data (Surface.sample (β i) n)) v *
          Recovery.Plane.Hole.Outside.digitLoss hk hs b.f g v := by
      rw [← hr]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Reading.wave,dite_eq_left (hk.trans hm)]
      rfl
    rw [hw]
    rw [Reading.norm_sub_lattice_sq] at he
    have hsum' : _ = ∫ σ, (b.value σ - t.value σ)^2 ∂(XY.freeState (β i)).toMeasure := hsum
    linarith only [he,h₀,hsum',hlim]
  exact hmain _ Finset.sdiff_subset hb _
    (Recovery.Plane.Hole.Forecast.forecast_le (data (Surface.sample (β i) n)) (Law.bits_le a D (i,n,k)) (b.abs_wave_le_one _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
