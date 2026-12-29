module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A record that contains the outer neighbours of a set screens this
set from all other spins of the free cube. The set of far spins may touch
the wall. The information density vanishes at every configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
open Plane (sample)
open Volume
open scoped InnerProductSpace Classical

variable {n : ℕ} {V J P Q S T : Finset Site} {σ : Config}

theorem mean_congr {f : Config → ℝ} {D : Set Site} (hf : DependsOn f D)
    (h : ∀ x ∈ D, x ∈ S ↔ x ∈ T) (σ : Config) : mean S f σ = mean T f σ := by
  refine integral_congr_ae (.of_forall fun τ => hf fun x hx => ?_)
  simp only [blend,h x hx]

def spin (n : ℕ) (x : Site) (σ : Config) : SpinSpace 2 := field (box n) 0 (read (box n) σ) x

def bond (n : ℕ) (e : Site × Fin 3) (σ : Config) : ℝ := ⟪spin n e.1 σ,spin n (target e) σ⟫_ℝ

theorem continuous_spin (n : ℕ) (x : Site) : Continuous (spin n x) := by
  unfold spin field
  by_cases h : x ∈ box n
  · simp only [dite_eq_left h]
    exact continuous_subtypeVal.comp (continuous_apply x)
  simp only [dite_eq_right h]
  exact continuous_const

theorem spin_congr {τ : Config} {x : Site} (h : σ x = τ x) : spin n x σ = spin n x τ := by
  unfold spin field
  split
  · exact congrArg Subtype.val h
  rfl

def inner (n : ℕ) (V : Finset Site) (σ : Config) : ℝ :=
  Real.exp (betaChi * ∑ e ∈ (incidentBonds (box n)).filter (· ∈ incidentBonds V), bond n e σ)

def outer (n : ℕ) (V : Finset Site) (σ : Config) : ℝ :=
  Real.exp (betaChi * ∑ e ∈ (incidentBonds (box n)).filter (· ∉ incidentBonds V), bond n e σ) /
    total n

theorem continuous_bonds (I : Finset (Site × Fin 3)) :
    Continuous fun σ => Real.exp (betaChi * ∑ e ∈ I, bond n e σ) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (continuous_spin n _).inner (continuous_spin n _)))

theorem continuous_inner' : Continuous (inner n V) := continuous_bonds _
theorem continuous_outer : Continuous (outer n V) := (continuous_bonds _).div_const _
theorem inner_pos (σ : Config) : 0 < inner n V σ := Real.exp_pos _
theorem outer_pos (σ : Config) : 0 < outer n V σ := div_pos (Real.exp_pos _) (total_pos n)

theorem split_weight (n : ℕ) (V : Finset Site) (σ : Config) :
    (cube n).f σ = inner n V σ * outer n V σ := by
  change Real.exp (betaChi * ∑ e ∈ incidentBonds (box n), bond n e σ) / total n = _
  rw [inner,outer,← mul_div_assoc,← Real.exp_add,← mul_add,sum_filter_add_sum_filter_not]

theorem inner_depends : DependsOn (inner n V) (neighborhood V : Set Site) := by
  intro σ τ h
  refine congrArg (fun z => Real.exp (betaChi * z)) (sum_congr rfl fun e he => ?_)
  obtain ⟨h₁,h₂⟩ := endpoints_mem (mem_filter.mp he).2
  unfold bond
  rw [spin_congr (h _ h₁),spin_congr (h _ h₂)]

theorem outer_depends : DependsOn (outer n V) (V : Set Site)ᶜ := by
  intro σ τ h
  refine congrArg (fun z => Real.exp (betaChi * z) / total n) (sum_congr rfl fun e he => ?_)
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_incident.mpr (mem_filter.mp he).2)
  unfold bond
  rw [spin_congr (h _ h₁),spin_congr (h _ h₂)]

/-- The two factors are averaged over disjoint sets of free spins. -/
theorem dens_split (h : neighborhood V ⊆ V ∪ S) (σ : Config) :
    (cube n).dens S σ = mean S (inner n V) σ * mean S (outer n V) σ := by
  have hb := (continuous_blend S).comp (Continuous.prodMk_right σ)
  have he : (cube n).f = fun τ => inner n V τ * outer n V τ := funext (split_weight n V)
  change mean S (cube n).f σ = _
  rw [he]
  refine integral_mul (f := fun τ => inner n V (blend S σ τ)) (g := fun τ => outer n V (blend S σ τ))
    (continuous_inner'.comp hb) (continuous_outer.comp hb) V ?_ ?_
  · intro τ τ' ht
    refine inner_depends fun x hx => ?_
    by_cases hs : x ∈ S
    · rw [blend_of_mem hs,blend_of_mem hs]
    rw [blend_of_notMem hs,blend_of_notMem hs]
    exact ht x ((mem_union.mp (h hx)).resolve_right hs)
  intro τ τ' ht
  refine outer_depends fun x hx => ?_
  by_cases hs : x ∈ S
  · rw [blend_of_mem hs,blend_of_mem hs]
  rw [blend_of_notMem hs,blend_of_notMem hs]
  exact ht x hx

/-- Once J contains the outer neighbours of V, spins inside V and
outside V have zero conditional information density. -/
theorem info_zero (h : neighborhood V ⊆ V ∪ J) (hP : P ⊆ V) (hQ : Disjoint Q V) (σ : Config) :
    (cube n).info (J ∪ P) (J ∪ Q) σ = 0 := by
  have hd : Disjoint P Q := (hQ.mono_right hP).symm
  have hs (A : Finset Site) (ha : J ⊆ A) : neighborhood V ⊆ V ∪ A :=
    h.trans (union_subset_union (Subset.refl _) ha)
  have hn (x) (hx : x ∈ neighborhood V) (hq : x ∈ Q) : x ∈ J :=
    (mem_union.mp (h hx)).resolve_left (disjoint_left.mp hQ hq)
  have h₁ : mean ((J ∪ P) ∪ Q) (inner n V) σ = mean (J ∪ P) (inner n V) σ :=
    mean_congr inner_depends (fun x hx => ⟨fun hh => (mem_union.mp hh).elim id
      (fun hq => mem_union_left _ (hn x hx hq)),fun hh => mem_union_left _ hh⟩) σ
  have h₂ : mean (J ∪ Q) (inner n V) σ = mean J (inner n V) σ :=
    mean_congr inner_depends (fun x hx => ⟨fun hh => (mem_union.mp hh).elim id (hn x hx),
      fun hh => mem_union_left _ hh⟩) σ
  have h₃ : mean ((J ∪ P) ∪ Q) (outer n V) σ = mean (J ∪ Q) (outer n V) σ :=
    mean_congr outer_depends (fun x hx => by
      have : x ∉ P := fun hp => hx (hP hp)
      simp only [mem_union]
      tauto) σ
  have h₄ : mean (J ∪ P) (outer n V) σ = mean J (outer n V) σ :=
    mean_congr outer_depends (fun x hx => by
      have : x ∉ P := fun hp => hx (hP hp)
      simp only [mem_union]
      tauto) σ
  have ha (A : Finset Site) := (mean_pos (continuous_inner' (n := n) (V := V)) inner_pos A σ).ne'
  have hb (A : Finset Site) := (mean_pos (continuous_outer (n := n) (V := V)) outer_pos A σ).ne'
  rw [Weight.info,union_eq,inter_eq hd,
    dens_split (hs _ (subset_union_left.trans subset_union_left)),dens_split h,
    dens_split (hs _ subset_union_left),dens_split (hs (J ∪ Q) subset_union_left),
    h₁,h₂,h₃,h₄,Real.log_mul (ha _) (hb _),Real.log_mul (ha _) (hb _),
    Real.log_mul (ha _) (hb _),Real.log_mul (ha _) (hb _)]
  ring

theorem cmi_zero (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n)
    (h : neighborhood V ⊆ V ∪ J) (hP : P ⊆ V) (hQ : Disjoint Q V) :
    cmi (sample n) J P Q = 0 := by
  rw [cmi_eq hj hp hq (hQ.mono_right hP).symm,funext (info_zero h hP hQ)]
  exact Weight.expect_const _ 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
