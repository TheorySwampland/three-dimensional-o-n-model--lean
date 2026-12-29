module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Layer
import Mathlib.Tactic.Ring

/-! # The zero-time amplitude

Integrate the lower half with the plane fixed. The plane density is the
square of one amplitude. With a further record at positive times the
density is a product of two amplitudes, one of them without the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (layer place)

variable {n : ℕ} {S : Finset Site} {x : Site} {e : Site × Fin 3} {σ τ : Config}

def high (n : ℕ) : Finset Site := (box n).filter fun x => 0 ≤ x 0

theorem mem_high : x ∈ high n ↔ x ∈ box n ∧ 0 ≤ x 0 := Finset.mem_filter

theorem mem_layer : x ∈ flat (layer n) ↔ x ∈ box n ∧ x 0 = 0 := by
  rw [flat,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Plane.Weight.member.mpr hy,rfl⟩
  rintro ⟨h,h₀⟩
  have he : place ![x 1,x 2] = x := by
    funext i
    fin_cases i
    · exact h₀.symm
    · rfl
    rfl
  exact ⟨_,Plane.Weight.member.mp (he.symm ▸ h),he⟩

theorem share_ends (h : share e ≠ 0) : 0 ≤ e.1 0 ∧ 0 ≤ target e 0 := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem continuous_bond (e : Site × Fin 3) : Continuous fun σ => bond σ e :=
  (continuous_subtypeVal.comp (continuous_apply _)).inner
    (continuous_subtypeVal.comp (continuous_apply _))

/-- Weight of a selected collection of bonds in the upper half. -/
def part (E : Finset (Site × Fin 3)) (σ : Config) : ℝ :=
  Real.exp (betaChi * ∑ e ∈ E, share e * bond σ e)

theorem continuous_part (E : Finset (Site × Fin 3)) : Continuous (part E) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_bond e)))

theorem part_pos (E : Finset (Site × Fin 3)) (σ : Config) : 0 < part E σ := Real.exp_pos _

theorem part_depends {E : Finset (Site × Fin 3)} {D : Set Site}
    (h : ∀ e ∈ E, share e ≠ 0 → e.1 ∈ D ∧ target e ∈ D) : DependsOn (part E) D := by
  intro σ τ hs
  refine congrArg (fun r => Real.exp (betaChi * r)) (Finset.sum_congr rfl fun e he => ?_)
  by_cases hn : share e = 0
  · rw [hn,zero_mul,zero_mul]
  obtain ⟨h₁,h₂⟩ := h e he hn
  rw [bond,bond,hs _ h₁,hs _ h₂]

theorem upper_eq (n : ℕ) : upper n = part (inner n) := rfl

theorem upper_depends (n : ℕ) : DependsOn (upper n) (high n : Set Site) :=
  part_depends fun _ he hs => ⟨mem_high.mpr ⟨(mem_inner.mp he).1,(share_ends hs).1⟩,
    mem_high.mpr ⟨(mem_inner.mp he).2,(share_ends hs).2⟩⟩

/-- Amplitude of the upper half after reading `S`. -/
def amp (n : ℕ) (S : Finset Site) (σ : Config) : ℝ := mean S (upper n) σ / √(total n)

theorem continuous_amp (n : ℕ) (S : Finset Site) : Continuous (amp n S) :=
  (continuous_mean (continuous_part _) S).div_const _

theorem amp_pos (n : ℕ) (S : Finset Site) (σ : Config) : 0 < amp n S σ :=
  div_pos (mean_pos (continuous_part _) (part_pos _) S σ) (Real.sqrt_pos.mpr (total_pos n))

theorem dens_amp (h₁ : flat (layer n) ⊆ S) (h₂ : ∀ x ∈ S, 0 ≤ x 0) (σ : Config) :
    (cube n).dens S σ = amp n S σ * amp n (flat (layer n)) σ := by
  let C := (box n).filter fun x => 0 < x 0
  have hu := continuous_part (inner n)
  have hb (S : Finset Site) (σ : Config) : Continuous fun τ => blend S σ τ :=
    (continuous_blend S).comp (Continuous.prodMk_right σ)
  have d₁ : DependsOn (fun τ => upper n (blend S σ τ)) (C : Set Site) := by
    intro τ ρ h
    refine upper_depends n fun x hx => ?_
    obtain ⟨hx,h₀⟩ := mem_high.mp hx
    by_cases hs : x ∈ S
    · rw [blend_of_mem hs,blend_of_mem hs]
    rw [blend_of_notMem hs,blend_of_notMem hs]
    exact h x (Finset.mem_filter.mpr ⟨hx,h₀.lt_of_ne fun he => hs (h₁ (mem_layer.mpr ⟨hx,he.symm⟩))⟩)
  have hr (τ : Config) : upper n (reflect (blend S σ τ)) =
      upper n (blend (flat (layer n)) σ (reflect τ)) := by
    refine upper_depends n fun x hx => ?_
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
  have d₂ : DependsOn (fun τ => upper n (reflect (blend S σ τ))) (C : Set Site)ᶜ := by
    intro τ ρ h
    dsimp only
    rw [hr,hr]
    refine upper_depends n fun x hx => ?_
    obtain ⟨hx,h₀⟩ := mem_high.mp hx
    by_cases hs : x ∈ flat (layer n)
    · rw [blend_of_mem hs,blend_of_mem hs]
    rw [blend_of_notMem hs,blend_of_notMem hs]
    refine h (fold x) fun hm => ?_
    have := (Finset.mem_filter.mp hm).2
    rw [fold_zero] at this
    omega
  have hi : (∫ τ, upper n (reflect (blend S σ τ)) ∂haar) = mean (flat (layer n)) (upper n) σ := by
    simp only [hr]
    have h := integral_map (μ := haar) continuous_reflect.measurable.aemeasurable
      (f := fun τ => upper n (blend (flat (layer n)) σ τ))
      (hu.comp (hb _ σ)).aestronglyMeasurable
    rw [reflect_preserving.map_eq] at h
    exact h.symm
  have hp := integral_mul (hu.comp (hb S σ)) (hu.comp (continuous_reflect.comp (hb S σ))) C d₁ d₂
  have hz : √(total n) * √(total n) = total n := Real.mul_self_sqrt (total_pos n).le
  rw [amp,amp,div_mul_div_comm,hz,← hi]
  refine Eq.trans ?_ (congrArg (· / total n) hp)
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun τ => congrArg (· / total n) (weight_upper n _))

theorem dens_layer (n : ℕ) (σ : Config) :
    (cube n).dens (flat (layer n)) σ = amp n (flat (layer n)) σ ^ 2 := by
  rw [dens_amp (Finset.Subset.refl _) fun x hx => (mem_layer.mp hx).2.ge,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
