module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Screen
import Mathlib.Tactic.Ring

/-! The finite-volume Markov identity on each thermal row, including
regions touching the exterior of the free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory Finset StatisticalMechanics
open Equator.Prior (cmi)
open Equator.Prior.Volume (Config Weight mean continuous_blend blend integral_mul
  blend_of_mem blend_of_notMem mean_pos union_eq inter_eq)
open Equator.Prior.Sheet (bond continuous_spin spin_congr mean_congr)
open Volume (cube total total_pos)
open scoped InnerProductSpace Classical

variable (β : ℝ) {n : ℕ} {V J P Q S T : Finset Site}

def insideWeight (n : ℕ) (V : Finset Site) (σ : Config) : ℝ :=
  Real.exp (β * ∑ e ∈ (incidentBonds (box n)).filter (· ∈ incidentBonds V), bond n e σ)

def outsideWeight (n : ℕ) (V : Finset Site) (σ : Config) : ℝ :=
  Real.exp (β * ∑ e ∈ (incidentBonds (box n)).filter (· ∉ incidentBonds V), bond n e σ) /
    total β n

theorem continuous_bonds (I : Finset (Site × Fin 3)) :
    Continuous fun σ => Real.exp (β * ∑ e ∈ I, bond n e σ) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (continuous_spin n _).inner (continuous_spin n _)))

theorem continuous_inside : Continuous (insideWeight β n V) := continuous_bonds β _
theorem continuous_outside : Continuous (outsideWeight β n V) := (continuous_bonds β _).div_const _
theorem inner_pos (σ : Config) : 0 < insideWeight β n V σ := Real.exp_pos _
theorem outer_pos (σ : Config) : 0 < outsideWeight β n V σ := div_pos (Real.exp_pos _) (total_pos β n)

theorem split_weight (n : ℕ) (V : Finset Site) (σ : Config) :
    (cube β n).f σ = insideWeight β n V σ * outsideWeight β n V σ := by
  change Real.exp (β * ∑ e ∈ incidentBonds (box n), bond n e σ) / total β n = _
  rw [insideWeight,outsideWeight,← mul_div_assoc,← Real.exp_add,← mul_add,sum_filter_add_sum_filter_not]

theorem inner_depends : DependsOn (insideWeight β n V) (neighborhood V : Set Site) := by
  intro σ τ h
  refine congrArg (fun z => Real.exp (β * z)) (sum_congr rfl fun e he => ?_)
  obtain ⟨h₁,h₂⟩ := endpoints_mem (mem_filter.mp he).2
  unfold bond
  rw [spin_congr (h _ h₁),spin_congr (h _ h₂)]

theorem outer_depends : DependsOn (outsideWeight β n V) (V : Set Site)ᶜ := by
  intro σ τ h
  refine congrArg (fun z => Real.exp (β * z) / total β n) (sum_congr rfl fun e he => ?_)
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_incident.mpr (mem_filter.mp he).2)
  unfold bond
  rw [spin_congr (h _ h₁),spin_congr (h _ h₂)]

/-- The two factors are averaged over disjoint sets of free spins. -/
theorem dens_split (h : neighborhood V ⊆ V ∪ S) (σ : Config) :
    (cube β n).dens S σ = mean S (insideWeight β n V) σ * mean S (outsideWeight β n V) σ := by
  have hb := (continuous_blend S).comp (Continuous.prodMk_right σ)
  have he : (cube β n).f = fun τ => insideWeight β n V τ * outsideWeight β n V τ := funext (split_weight β n V)
  change mean S (cube β n).f σ = _
  rw [he]
  refine integral_mul (f := fun τ => insideWeight β n V (blend S σ τ)) (g := fun τ => outsideWeight β n V (blend S σ τ))
    ((continuous_inside β).comp hb) ((continuous_outside β).comp hb) V ?_ ?_
  · intro τ τ' ht
    refine inner_depends β fun x hx => ?_
    by_cases hs : x ∈ S
    · rw [blend_of_mem hs,blend_of_mem hs]
    rw [blend_of_notMem hs,blend_of_notMem hs]
    exact ht x ((mem_union.mp (h hx)).resolve_right hs)
  intro τ τ' ht
  refine outer_depends β fun x hx => ?_
  by_cases hs : x ∈ S
  · rw [blend_of_mem hs,blend_of_mem hs]
  rw [blend_of_notMem hs,blend_of_notMem hs]
  exact ht x hx

/-- Once J contains the outer neighbours of V, spins inside V and
outside V have zero conditional information density. -/
theorem info_zero (h : neighborhood V ⊆ V ∪ J) (hP : P ⊆ V) (hQ : Disjoint Q V) (σ : Config) :
    (cube β n).info (J ∪ P) (J ∪ Q) σ = 0 := by
  have hd : Disjoint P Q := (hQ.mono_right hP).symm
  have hs (A : Finset Site) (ha : J ⊆ A) : neighborhood V ⊆ V ∪ A :=
    h.trans (union_subset_union (Subset.refl _) ha)
  have hn (x) (hx : x ∈ neighborhood V) (hq : x ∈ Q) : x ∈ J :=
    (mem_union.mp (h hx)).resolve_left (disjoint_left.mp hQ hq)
  have h₁ : mean ((J ∪ P) ∪ Q) (insideWeight β n V) σ = mean (J ∪ P) (insideWeight β n V) σ :=
    mean_congr (inner_depends β) (fun x hx => ⟨fun hh => (mem_union.mp hh).elim id
      (fun hq => mem_union_left _ (hn x hx hq)),fun hh => mem_union_left _ hh⟩) σ
  have h₂ : mean (J ∪ Q) (insideWeight β n V) σ = mean J (insideWeight β n V) σ :=
    mean_congr (inner_depends β) (fun x hx => ⟨fun hh => (mem_union.mp hh).elim id (hn x hx),
      fun hh => mem_union_left _ hh⟩) σ
  have h₃ : mean ((J ∪ P) ∪ Q) (outsideWeight β n V) σ = mean (J ∪ Q) (outsideWeight β n V) σ :=
    mean_congr (outer_depends β) (fun x hx => by
      have : x ∉ P := fun hp => hx (hP hp)
      simp only [mem_union]
      tauto) σ
  have h₄ : mean (J ∪ P) (outsideWeight β n V) σ = mean J (outsideWeight β n V) σ :=
    mean_congr (outer_depends β) (fun x hx => by
      have : x ∉ P := fun hp => hx (hP hp)
      simp only [mem_union]
      tauto) σ
  have ha (A : Finset Site) := (mean_pos (continuous_inside β (n := n) (V := V)) (inner_pos β) A σ).ne'
  have hb (A : Finset Site) := (mean_pos (continuous_outside β (n := n) (V := V)) (outer_pos β) A σ).ne'
  rw [Weight.info,union_eq,inter_eq hd,
    dens_split β (hs _ (subset_union_left.trans subset_union_left)),dens_split β h,
    dens_split β (hs _ subset_union_left),dens_split β (hs (J ∪ Q) subset_union_left),
    h₁,h₂,h₃,h₄,Real.log_mul (ha _) (hb _),Real.log_mul (ha _) (hb _),
    Real.log_mul (ha _) (hb _),Real.log_mul (ha _) (hb _)]
  ring

theorem cmi_zero (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n)
    (h : neighborhood V ⊆ V ∪ J) (hP : P ⊆ V) (hQ : Disjoint Q V) :
    cmi (sample β n) J P Q = 0 := by
  rw [Volume.cmi_eq β hj hp hq (hQ.mono_right hP).symm,funext (info_zero β h hP hQ)]
  exact Weight.expect_const _ 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
