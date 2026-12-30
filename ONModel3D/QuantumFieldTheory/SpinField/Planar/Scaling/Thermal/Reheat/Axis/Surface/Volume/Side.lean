module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Side

/-! Factor the upper Boltzmann amplitude over a separating record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics
open Equator.Plane (layer place)
open UniqueCFT.Entropy
open Equator.Prior (Cut flat Adjacent)
open Equator.Prior.Volume (Config blend blend_of_mem blend_of_notMem continuous_blend mean
  continuous_mean mean_depends mean_pos integral_mul inner mem_inner share high mem_high
  share_ends reach cover_flat right_free start grow)

variable (β : ℝ)
variable {n : ℕ} {Z A B : Finset Sweep.Site} {S T : Finset Site} {x y : Site}

section Separation

variable (c : Cut n Z A B T)

include c

/-- The amplitude after reading the plane and the separating record is a
product of a function of the first end and a function of the second. -/
theorem factor : ∃ f g : Config → ℝ, Continuous f ∧ Continuous g ∧ (∀ σ, 0 < f σ) ∧
    (∀ σ, 0 < g σ) ∧ DependsOn f ((flat Z ∪ flat A ∪ T : Finset Site) : Set Site) ∧
    DependsOn g ((flat Z ∪ flat B ∪ T : Finset Site) : Set Site) ∧
    ∀ σ, amp β n (flat (layer n) ∪ T) σ = f σ * g σ := by
  let S := flat Z ∪ T
  let C := reach n A S
  let R := flat (layer n) ∪ T
  let p := fun e : Site × Fin 3 => e.1 ∈ C ∨ target e ∈ C
  let E := (inner n).filter p
  let F := (inner n).filter fun e => ¬ p e
  have he (σ : Config) : upper β n σ = part β E σ * part β F σ := by
    rw [upper,part,part,← Real.exp_add,← mul_add,Finset.sum_filter_add_sum_filter_not]
  have hh {e : Site × Fin 3} (h : e ∈ inner n) (hs : share e ≠ 0) :
      e.1 ∈ high n ∧ target e ∈ high n :=
    ⟨mem_high.mpr ⟨(mem_inner.mp h).1,(share_ends hs).1⟩,
      mem_high.mpr ⟨(mem_inner.mp h).2,(share_ends hs).2⟩⟩
  have d₁ : DependsOn (part β E) ((C ∪ S : Finset Site) : Set Site) := by
    refine part_depends β fun e h hs => ?_
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := hh hi hs
    have hn (x y : Site) (hx : x ∈ C) (hy : y ∈ high n) (ha : Adjacent x y) :
        x ∈ C ∪ S ∧ y ∈ C ∪ S := by
      refine ⟨Finset.mem_union_left _ hx,?_⟩
      by_cases hm : y ∈ S
      · exact Finset.mem_union_right _ hm
      exact Finset.mem_union_left _ (grow c hx hy hm ha)
    rcases hp with hp|hp
    · exact hn _ _ hp h₂ ⟨e.2,Or.inl rfl⟩
    exact (hn _ _ hp h₁ ⟨e.2,Or.inr rfl⟩).symm
  have d₂ : DependsOn (part β F) (C : Set Site)ᶜ := by
    refine part_depends β fun e h _ => ?_
    exact not_or.mp (Finset.mem_filter.mp h).2
  have hb (σ : Config) : Continuous fun τ => blend R σ τ :=
    (continuous_blend R).comp (Continuous.prodMk_right σ)
  have hz := Real.sqrt_pos.mpr (total_pos β n)
  refine ⟨fun σ => mean R (part β E) σ / √(total β n),mean R (part β F),
    (continuous_mean (continuous_part β E) R).div_const _,continuous_mean (continuous_part β F) R,
    fun σ => div_pos (mean_pos (continuous_part β E) (part_pos β E) R σ) hz,
    mean_pos (continuous_part β F) (part_pos β F) R,?_,?_,?_⟩
  · intro σ τ h
    refine congrArg (· / √(total β n)) (mean_depends d₁ R fun x hx => h x ?_)
    obtain ⟨hc,hr⟩ := hx
    rcases Finset.mem_union.mp hc with hc|hc
    · rcases Finset.mem_union.mp hr with hr|hr
      · rw [cover_flat c] at hr
        rcases Finset.mem_union.mp hr with hr|hr
        · exact Finset.mem_union_left _ hr
        exact (right_free c hr hc).elim
      exact Finset.mem_union_right _ hr
    rcases Finset.mem_union.mp hc with hc|hc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
    exact Finset.mem_union_right _ hc
  · intro σ τ h
    refine mean_depends d₂ R fun x hx => h x ?_
    obtain ⟨hc,hr⟩ := hx
    rcases Finset.mem_union.mp hr with hr|hr
    · rw [cover_flat c] at hr
      rcases Finset.mem_union.mp hr with hr|hr
      · rcases Finset.mem_union.mp hr with hr|hr
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
        exact (hc (start c hr)).elim
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    exact Finset.mem_union_right _ hr
  intro σ
  have e₁ : DependsOn (fun τ => part β E (blend R σ τ)) (C : Set Site) := by
    intro τ ρ h
    refine d₁ fun x hx => ?_
    by_cases hr : x ∈ R
    · rw [blend_of_mem hr,blend_of_mem hr]
    rw [blend_of_notMem hr,blend_of_notMem hr]
    refine h x ((Finset.mem_union.mp hx).resolve_right fun hs => hr ?_)
    rcases Finset.mem_union.mp hs with hs|hs
    · exact Finset.mem_union_left _ ((cover_flat c) ▸
        Finset.mem_union_left _ (Finset.mem_union_left _ hs))
    exact Finset.mem_union_right _ hs
  have e₂ : DependsOn (fun τ => part β F (blend R σ τ)) (C : Set Site)ᶜ := by
    intro τ ρ h
    refine d₂ fun x hx => ?_
    by_cases hr : x ∈ R
    · rw [blend_of_mem hr,blend_of_mem hr]
    rw [blend_of_notMem hr,blend_of_notMem hr]
    exact h x hx
  have hi := integral_mul ((continuous_part β E).comp (hb σ)) ((continuous_part β F).comp (hb σ))
    C e₁ e₂
  change mean R (upper β n) σ / √(total β n) = _
  rw [div_mul_eq_mul_div]
  refine congrArg (· / √(total β n)) (Eq.trans ?_ hi)
  exact integral_congr_ae (.of_forall fun τ => he _)

end Separation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end
