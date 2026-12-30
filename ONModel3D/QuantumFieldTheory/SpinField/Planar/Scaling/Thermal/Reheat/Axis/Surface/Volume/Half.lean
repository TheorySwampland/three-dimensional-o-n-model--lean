module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Digit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The upper marginal is the amplitude for the thermal layer.
Cell distortion controlled by the actual absolute coupling.
Identify a cylinder weight in the digit law with the marginal
of the true thermal angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Prior.Volume (Weight Config haar blend blend_of_mem blend_of_notMem
  continuous_blend mean continuous_mean mean_pos integral_mul fold fold_zero fold_plane reflect
  continuous_reflect reflect_preserving inner mem_inner bond share high mem_high mem_layer
  share_ends continuous_bond)

variable (β : ℝ)
variable {n : ℕ} {S : Finset Site} {x : Site} {e : Site × Fin 3} {σ τ : Config}

/-- Weight of a selected collection of bonds in the upper half. -/
def part (E : Finset (Site × Fin 3)) (σ : Config) : ℝ :=
  Real.exp (β * ∑ e ∈ E, share e * bond σ e)

theorem continuous_part (E : Finset (Site × Fin 3)) : Continuous (part β E) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_bond e)))

theorem part_pos (E : Finset (Site × Fin 3)) (σ : Config) : 0 < part β E σ := Real.exp_pos _

theorem part_depends {E : Finset (Site × Fin 3)} {D : Set Site}
    (h : ∀ e ∈ E, share e ≠ 0 → e.1 ∈ D ∧ target e ∈ D) : DependsOn (part β E) D := by
  intro σ τ hs
  refine congrArg (fun r => Real.exp (β * r)) (Finset.sum_congr rfl fun e he => ?_)
  by_cases hn : share e = 0
  · rw [hn,zero_mul,zero_mul]
  obtain ⟨h₁,h₂⟩ := h e he hn
  rw [bond,bond,hs _ h₁,hs _ h₂]

theorem upper_eq (n : ℕ) : upper β n = part β (inner n) := rfl

theorem upper_depends (n : ℕ) : DependsOn (upper β n) (high n : Set Site) :=
  part_depends β fun _ he hs => ⟨mem_high.mpr ⟨(mem_inner.mp he).1,(share_ends hs).1⟩,
    mem_high.mpr ⟨(mem_inner.mp he).2,(share_ends hs).2⟩⟩

/-- Amplitude of the upper half after reading `S`. -/
def amp (n : ℕ) (S : Finset Site) (σ : Config) : ℝ := mean S (upper β n) σ / √(total β n)

theorem continuous_amp (n : ℕ) (S : Finset Site) : Continuous (amp β n S) :=
  (continuous_mean (continuous_part β _) S).div_const _

theorem amp_pos (n : ℕ) (S : Finset Site) (σ : Config) : 0 < amp β n S σ :=
  div_pos (mean_pos (continuous_part β _) (part_pos β _) S σ) (Real.sqrt_pos.mpr (total_pos β n))

theorem dens_amp (h₁ : flat (layer n) ⊆ S) (h₂ : ∀ x ∈ S, 0 ≤ x 0) (σ : Config) :
    (cube β n).dens S σ = amp β n S σ * amp β n (flat (layer n)) σ := by
  let C := (box n).filter fun x => 0 < x 0
  have hu := continuous_part β (inner n)
  have hb (S : Finset Site) (σ : Config) : Continuous fun τ => blend S σ τ :=
    (continuous_blend S).comp (Continuous.prodMk_right σ)
  have d₁ : DependsOn (fun τ => upper β n (blend S σ τ)) (C : Set Site) := by
    intro τ ρ h
    refine upper_depends β n fun x hx => ?_
    obtain ⟨hx,h₀⟩ := mem_high.mp hx
    by_cases hs : x ∈ S
    · rw [blend_of_mem hs,blend_of_mem hs]
    rw [blend_of_notMem hs,blend_of_notMem hs]
    exact h x (Finset.mem_filter.mpr ⟨hx,h₀.lt_of_ne fun he => hs (h₁ (mem_layer.mpr ⟨hx,he.symm⟩))⟩)
  have hr (τ : Config) : upper β n (reflect (blend S σ τ)) =
      upper β n (blend (flat (layer n)) σ (reflect τ)) := by
    refine upper_depends β n fun x hx => ?_
    obtain ⟨hx,h₀⟩ := mem_high.mp hx
    change blend S σ τ (fold x) = _
    rcases h₀.eq_or_lt with he|hl
    · have hm := mem_layer.mpr ⟨hx,he.symm⟩
      rw [fold_plane he.symm,blend_of_mem (h₁ hm),blend_of_mem hm]
    have hn : fold x ∉ S := fun hm => by
      have := h₂ _ hm
      rw [fold_zero] at this
      omega
    rw [blend_of_notMem hn,blend_of_notMem fun hm => hl.ne' (mem_layer.mp hm).2]
    rfl
  have d₂ : DependsOn (fun τ => upper β n (reflect (blend S σ τ))) (C : Set Site)ᶜ := by
    intro τ ρ h
    dsimp only
    rw [hr,hr]
    refine upper_depends β n fun x hx => ?_
    obtain ⟨hx,h₀⟩ := mem_high.mp hx
    by_cases hs : x ∈ flat (layer n)
    · rw [blend_of_mem hs,blend_of_mem hs]
    rw [blend_of_notMem hs,blend_of_notMem hs]
    refine h (fold x) fun hm => ?_
    have := (Finset.mem_filter.mp hm).2
    rw [fold_zero] at this
    omega
  have hi : (∫ τ, upper β n (reflect (blend S σ τ)) ∂haar) = mean (flat (layer n)) (upper β n) σ := by
    simp only [hr]
    have h := integral_map (μ := haar) continuous_reflect.measurable.aemeasurable
      (f := fun τ => upper β n (blend (flat (layer n)) σ τ))
      (hu.comp (hb _ σ)).aestronglyMeasurable
    rw [reflect_preserving.map_eq] at h
    exact h.symm
  have hp := integral_mul (hu.comp (hb S σ)) (hu.comp (continuous_reflect.comp (hb S σ))) C d₁ d₂
  have hz : √(total β n) * √(total β n) = total β n := Real.mul_self_sqrt (total_pos β n).le
  rw [amp,amp,div_mul_div_comm,hz,← hi]
  refine Eq.trans ?_ (congrArg (· / total β n) hp)
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun τ => congrArg (· / total β n) (weight_upper β n _))

theorem dens_layer (n : ℕ) (σ : Config) :
    (cube β n).dens (flat (layer n)) σ = amp β n (flat (layer n)) σ ^ 2 := by
  rw [dens_amp β (Finset.Subset.refl _) fun x hx => (mem_layer.mp hx).2.ge,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics
open Equator.Prior.Volume (Config haar blend blend_of_mem blend_of_notMem continuous_blend
  integrable inner Near Close bond_close)

variable (β : ℝ)
variable {ε δ a b c d : ℝ}

/-- Logarithmic sensitivity of the free cube to its spins. -/
def rate (n : ℕ) : ℝ := |β| * (2 * (inner n).card)

theorem rate_nonneg (n : ℕ) : 0 ≤ rate β n := by unfold rate; positivity

theorem weight_close {n : ℕ} {σ τ : Config} (h : ∀ x, ‖(σ x).val - (τ x).val‖ ≤ δ) :
    (cube β n).f σ ≤ Real.exp (rate β n * δ) * (cube β n).f τ := by
  change weight β (box n) 0 _ / total β n ≤ _ * (weight β (box n) 0 _ / total β n)
  rw [weight_inner β,weight_inner β,← mul_div_assoc,← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (total_pos β n).le
  rw [← sub_le_iff_le_add,← mul_sub,← Finset.sum_sub_distrib]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,rate,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum fun e _ => bond_close h e).trans_eq ?_)) (abs_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

theorem dens_close {n : ℕ} {S : Finset Site} {σ τ : Config} (hδ : 0 ≤ δ) (h : Close δ S σ τ) :
    Near (rate β n * δ) ((cube β n).dens S σ) ((cube β n).dens S τ) := by
  have hh (σ τ : Config) (h : Close δ S σ τ) :
      (cube β n).dens S σ ≤ Real.exp (rate β n * δ) * (cube β n).dens S τ := by
    have hc (σ : Config) : Continuous fun ρ => (cube β n).f (blend S σ ρ) :=
      (cube β n).continuous.comp ((continuous_blend S).comp (Continuous.prodMk_right σ))
    refine (integral_mono (integrable (hc σ) haar) ((integrable (hc τ) haar).const_mul _)
      fun ρ => weight_close β fun x => ?_).trans_eq (integral_const_mul _ _)
    by_cases hx : x ∈ S
    · rw [blend_of_mem hx,blend_of_mem hx]
      exact h x hx
    rw [blend_of_notMem hx,blend_of_notMem hx,sub_self,norm_zero]
    exact hδ
  exact ⟨hh σ τ h,hh τ σ fun x hx => (norm_sub_rev _ _).trans_le (h x hx)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics PhaseDiagram UniqueCFT.Entropy
open Equator.Plane (layer place word measurable_word data digit coordinate block mem_block)
open Equator.Plane.Angle (bin bit parent unit recover)
open Equator.Prior.Volume (Config haar integrable mean integral_mean_mul_of)

variable (β : ℝ)
variable {n k : ℕ} {A : Finset Sweep.Site} {σ τ : Config}

theorem data_real {S : Finset Site} (hs : S ⊆ box n) {E : Set (Equator.Plane.Bit → Bool)}
    (he : MeasurableSet E) (hd : ∀ σ τ : Config, (∀ x ∈ S, σ x = τ x) → (word σ ∈ E ↔ word τ ∈ E)) :
    (data (sample β n)).toMeasure.real E = ∫ σ in word ⁻¹' E, (cube β n).dens S σ ∂haar := by
  have hm := measurable_word he
  have h₁ : (data (sample β n)).toMeasure.real E = (sample β n).toMeasure.real (word ⁻¹' E) := by
    rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,Measure.map_apply measurable_word he]
    rfl
  let G : Set (Pattern 2 S) := (fun η => fillRegion S XY.aligned η) ⁻¹' (word ⁻¹' E)
  have hg : MeasurableSet G := (continuous_fill S _).measurable hm
  have hh : LayerBridge.Exterior.read S ⁻¹' G = word ⁻¹' E := by
    ext σ
    refine hd _ σ fun x hx => ?_
    exact dite_eq_left hx
  have hi := cube_fits β hs G hg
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
  have hq := integral_mean_mul_of (f := (cube β n).f) (g := (word ⁻¹' E).indicator fun _ => (1:ℝ))
    (by rw [hp]; exact (integrable (cube β n).continuous haar).indicator hm) ho
  rw [hp (mean S (cube β n).f),hp (cube β n).f,integral_indicator hm,integral_indicator hm] at hq
  rw [h₁,hi]
  exact hq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end
