module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Compare
import Mathlib.Tactic.Positivity

/-! Compare the digit amplitude with the continuous angle density.
The sensitivity of the finite field contributes the sum of its
absolute coefficients at this fixed volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude

open Filter MeasureTheory UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Prior.Volume (Config Weight Near Close bond_close blend blend_of_mem blend_of_notMem
  continuous_blend haar integrable mean integral_mean_mul_of cell width width_nonneg volume
  measurable_slot cover_flat pair slot_congr joint_close cell_close volume_joint)
open StatisticalMechanics PhaseDiagram
open PhaseDiagram.XY.Current (internalBonds)
open NonGaussian (betaChi)
open Equator.Plane (word measurable_word data block)
open scoped Topology

variable {n : ℕ} (u : Mirror n) {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ}

def rate :=
  (∑ _e ∈ internalBonds (box n), |betaChi| * 2) + ∑ i ∈ box n, |Cut.extend u.field i|

theorem rate_nonneg : 0 ≤ rate u := by
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem weight_close {δ : ℝ} {σ τ : Config} (h : ∀ i, ‖(σ i).val - (τ i).val‖ ≤ δ) :
    u.law.f σ ≤ Real.exp (rate u * δ) * u.law.f τ := by
  rw [Mirror.law,Cut.tilted_part,Cut.tilted_part,Cut.part,Cut.part,← mul_div_assoc,← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (LeeYang.partition_pos (Current.Twist.continuous_action _)).le
  rw [← sub_le_iff_le_add,add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    rate,add_mul,Finset.sum_mul,Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
  · rw [← mul_sub,mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bond_close h e) (abs_nonneg _)
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le
    ((σ i).val - (τ i).val) 0).trans (h i)) (abs_nonneg _)

theorem dens_close {δ : ℝ} {S : Finset Site} {σ τ : Config} (hδ : 0 ≤ δ) (h : Close δ S σ τ) :
    Near (rate u * δ) (u.law.dens S σ) (u.law.dens S τ) := by
  have hh (σ τ : Config) (h : Close δ S σ τ) :
      u.law.dens S σ ≤ Real.exp (rate u * δ) * u.law.dens S τ := by
    have hc (σ : Config) : Continuous fun ρ => u.law.f (blend S σ ρ) :=
      u.law.continuous.comp ((continuous_blend S).comp (Continuous.prodMk_right σ))
    refine (integral_mono (integrable (hc σ) haar) ((integrable (hc τ) haar).const_mul _)
      fun ρ => weight_close u fun x => ?_).trans_eq (integral_const_mul _ _)
    by_cases hx : x ∈ S
    · rw [blend_of_mem hx,blend_of_mem hx]
      exact h x hx
    rw [blend_of_notMem hx,blend_of_notMem hx,sub_self,norm_zero]
    exact hδ
  exact ⟨hh σ τ h,hh τ σ fun x hx => (norm_sub_rev _ _).trans_le (h x hx)⟩

theorem data_real {S : Finset Site} {E : Set (Plane.Bit → Bool)}
    (he : MeasurableSet E) (hd : ∀ σ τ : Config, (∀ x ∈ S, σ x = τ x) → (word σ ∈ E ↔ word τ ∈ E)) :
    (data (Turn.ensemble u.law)).toMeasure.real E = ∫ σ in word ⁻¹' E, u.law.dens S σ ∂haar := by
  have hm := measurable_word he
  have h₁ : (data (Turn.ensemble u.law)).toMeasure.real E = (Turn.ensemble u.law).toMeasure.real (word ⁻¹' E) := by
    rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,Measure.map_apply measurable_word he]
    rfl
  let G : Set (Pattern 2 S) := (fun η => fillRegion S XY.aligned η) ⁻¹' (word ⁻¹' E)
  have hg : MeasurableSet G := (continuous_fill S _).measurable hm
  have hh : LayerBridge.Exterior.read S ⁻¹' G = word ⁻¹' E := by
    ext σ
    refine hd _ σ fun x hx => ?_
    exact dite_eq_left hx
  have hi := Turn.ensemble_fits u.law S G hg
  rw [hh] at hi
  have ho : DependsOn ((word ⁻¹' E).indicator fun _ => (1:ℝ)) (S : Set Site) := by
    intro σ τ h
    have := hd σ τ h
    by_cases hx : σ ∈ word ⁻¹' E
    · have hy : τ ∈ word ⁻¹' E := this.mp hx
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    have hy : τ ∉ word ⁻¹' E := mt this.mpr hx
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]
  have hp (f : Config → ℝ) : (fun σ => f σ * (word ⁻¹' E).indicator (fun _ => (1:ℝ)) σ) =
      (word ⁻¹' E).indicator f := by
    funext σ
    by_cases hx : σ ∈ word ⁻¹' E
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,mul_one]
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,mul_zero]
  have hq := integral_mean_mul_of (f := u.law.f) (g := (word ⁻¹' E).indicator fun _ => (1:ℝ))
    (by rw [hp]; exact (integrable u.law.continuous haar).indicator hm) ho
  rw [hp (mean S u.law.f),hp u.law.f,integral_indicator hm,integral_indicator hm] at hq
  rw [h₁,hi]
  exact hq.symm

variable {k : ℕ} {m : Config} (c : Equator.Prior.Cut n Z A B T)

/-- Middle value of the two amplitudes. -/
def middle (k : ℕ) (Z A B : Finset Sweep.Site) (m x y : Config) : ℝ :=
  √(volume k A (cell k A x) * volume k B (cell k B y) *
    (u.law.dens (flat (layer n)) (pair A B m x y) / u.law.dens (flat Z) m))

include c in
theorem digit_near (hp : UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) (cell k Z m) ≠ 0)
    (x y : Config) :
    Near (2 * (rate u * width k)) (amplitude (PinnedLaw (data (Turn.ensemble u.law)) (cell k Z m))
      (block k A) (block k B) (cell k A x) (cell k B y)) (middle u k Z A B m x y) := by
  let e := rate u * width k
  have he : 0 ≤ e := mul_nonneg (rate_nonneg u) (width_nonneg k)
  let D := u.law.dens
  have hd (S : Finset Site) (σ : Config) : 0 < D S σ := u.law.dens_pos S σ
  let E := cell k Z ⁻¹' {cell k Z m} ∩ (cell k A ⁻¹' {cell k A x} ∩ cell k B ⁻¹' {cell k B y})
  have hE : MeasurableSet E := (measurable_slot ..).inter ((measurable_slot ..).inter
    (measurable_slot ..))
  have hz : flat Z ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have ha : flat A ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have hb : flat B ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have h₁ : (data (Turn.ensemble u.law)).toMeasure.real (cylinder (cell k Z m) ∩
      (cylinder (cell k A x) ∩ cylinder (cell k B y))) = ∫ σ in E, D (flat (layer n)) σ ∂haar :=
    data_real u (S := flat (layer n)) ((measurableSet_cylinder _).inter ((measurableSet_cylinder _).inter
      (measurableSet_cylinder _))) fun σ τ h => and_congr
        (slot_congr (i := cell k Z m) fun x hx => h x (hz hx)) (and_congr
          (slot_congr (i := cell k A x) fun x hx => h x (ha hx))
          (slot_congr (i := cell k B y) fun x hx => h x (hb hx)))
  have h₂ : UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) (cell k Z m) =
      ∫ σ in cell k Z ⁻¹' {cell k Z m}, D (flat Z) σ ∂haar :=
    data_real u (S := flat Z) (measurableSet_cylinder _) fun σ τ h =>
      slot_congr (i := cell k Z m) h
  have n₁ : Near e (∫ σ in E, D (flat (layer n)) σ ∂haar)
      (haar.real E * D (flat (layer n)) (pair A B m x y)) :=
    Near.integral hE (integrable (u.law.continuous_dens _) haar).integrableOn fun σ hσ =>
      dens_close u (width_nonneg k) (joint_close c hσ.1 hσ.2.1 hσ.2.2)
  have n₂ : Near e (∫ σ in cell k Z ⁻¹' {cell k Z m}, D (flat Z) σ ∂haar)
      (volume k Z (cell k Z m) * D (flat Z) m) :=
    Near.integral (measurable_slot ..) (integrable (u.law.continuous_dens _) haar).integrableOn
      fun σ hσ => dens_close u (width_nonneg k) (cell_close hσ)
  have hv : volume k Z (cell k Z m) ≠ 0 := by
    intro h
    rw [h₂] at hp
    have h₃ := n₂.1
    rw [h,zero_mul,mul_zero] at h₃
    exact hp (le_antisymm h₃ (integral_nonneg fun σ => (hd _ σ).le))
  have n₃ := n₁.div n₂ (integral_nonneg fun σ => (hd _ σ).le)
    (mul_nonneg measureReal_nonneg (hd _ _).le) (integral_nonneg fun σ => (hd _ σ).le)
    (mul_nonneg measureReal_nonneg (hd _ _).le)
  rw [← h₁,← h₂,← pinned_apply _ _ hp,volume_joint c,mul_assoc,mul_div_mul_left _ _ hv,
    mul_div_assoc] at n₃
  have n₄ := n₃.sqrt (add_nonneg he he)
  rw [← two_mul] at n₄
  exact n₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude
end
