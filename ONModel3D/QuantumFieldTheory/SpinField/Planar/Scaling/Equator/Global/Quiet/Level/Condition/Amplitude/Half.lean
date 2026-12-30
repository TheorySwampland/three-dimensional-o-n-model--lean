module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Side
import Mathlib.Tactic.Ring

/-! A symmetric field gives a product of two reflected half weights.
Plane bonds and plane sources are shared equally. With the plane fixed
the lower half integrates to the unrecorded upper amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude

open MeasureTheory StatisticalMechanics Finset
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open NonGaussian (betaChi)
open Equator.Plane (layer)
open Equator.Prior (flat)
open Equator.Prior.Volume (Config Weight fold fold_box fold_fold fold_zero fold_plane reflect
  continuous_reflect reflect_preserving share share_add share_ends foldBond foldBond_mem
  foldBond_foldBond bond bond_fold mem_inner high mem_high mem_layer mean mean_pos continuous_mean
  blend blend_of_mem blend_of_notMem continuous_blend haar)

structure Mirror (n : ℕ) where
  field : ↥(box n) → ℝ
  symm : ∀ i, Cut.extend field (fold i) = Cut.extend field i

variable {n : ℕ} (u : Mirror n)

abbrev Mirror.law := Turn.tilted u.field

def normal := √(LeeYang.partition (Current.Twist.action (box n) u.field))

theorem normal_pos : 0 < normal u :=
  Real.sqrt_pos.mpr (LeeYang.partition_pos (Current.Twist.continuous_action _))

def field (i : Site) :=
  if 0 < i 0 then Cut.extend u.field i else if i 0 = 0 then Cut.extend u.field i / 2 else 0

theorem field_add (i : Site) : field u i + field u (fold i) = Cut.extend u.field i := by
  simp only [field,fold_zero,u.symm]
  split_ifs <;> first | (exfalso; omega) | ring

def upper (σ : Config) :=
  Cut.part (internalBonds (box n)) (fun e => betaChi * share e) (box n) (field u) σ / normal u

theorem continuous_upper : Continuous (upper u) := (Cut.continuous_part ..).div_const _

theorem upper_pos (σ : Config) : 0 < upper u σ := div_pos (Real.exp_pos _) (normal_pos u)

theorem high_ends {e : Site × Fin 3} (h : e ∈ internalBonds (box n)) (hs : betaChi * share e ≠ 0) :
    e.1 ∈ high n ∧ target e ∈ high n := by
  obtain ⟨h₁,h₂⟩ := mem_internal.mp h
  obtain ⟨h₃,h₄⟩ := share_ends (right_ne_zero_of_mul hs)
  exact ⟨mem_high.mpr ⟨h₁,h₃⟩,mem_high.mpr ⟨h₂,h₄⟩⟩

theorem upper_depends : DependsOn (upper u) (high n : Set Site) := by
  intro σ τ h
  refine congrArg (· / normal u) (Cut.part_depends (fun _ he hs => high_ends he hs)
    (fun i hi hs => mem_high.mpr ⟨hi,?_⟩) h)
  by_contra hn
  exact hs (by simp [field,show ¬ 0 < i 0 by omega,show i 0 ≠ 0 by omega])

theorem product (σ : Config) : u.law.f σ = upper u σ * upper u (reflect σ) := by
  let E := internalBonds (box n)
  have hm {e : Site × Fin 3} (he : e ∈ E) : foldBond e ∈ E :=
    mem_internal.mpr (mem_inner.mp (foldBond_mem (mem_inner.mpr (mem_internal.mp he))))
  have he : ∑ e ∈ E, betaChi * share e * bond (reflect σ) e =
      ∑ e ∈ E, betaChi * share (foldBond e) * bond σ e := by
    refine sum_nbij' foldBond foldBond (fun _ => hm) (fun _ => hm)
      (fun e _ => foldBond_foldBond e) (fun e _ => foldBond_foldBond e) fun e _ => ?_
    rw [foldBond_foldBond,bond_fold]
  have hi : ∑ i ∈ box n, field u i * (reflect σ i).val 0 =
      ∑ i ∈ box n, field u (fold i) * (σ i).val 0 := by
    refine sum_nbij' fold fold (fun _ => fold_box.mpr) (fun _ => fold_box.mpr)
      (fun _ _ => fold_fold _) (fun _ _ => fold_fold _) fun i _ => ?_
    rw [fold_fold]
    rfl
  have hz : normal u * normal u = LeeYang.partition (Current.Twist.action (box n) u.field) :=
    Real.mul_self_sqrt (LeeYang.partition_pos (Current.Twist.continuous_action _)).le
  rw [upper,upper,div_mul_div_comm,hz,Mirror.law,Cut.tilted_part,Cut.part,Cut.part,Cut.part,
    ← Real.exp_add,add_add_add_comm,hi]
  unfold E at he
  rw [he,← sum_add_distrib,← sum_add_distrib]
  refine congrArg (fun r => Real.exp r / _) (congrArg₂ (· + ·) (sum_congr rfl fun e _ => ?_)
    (sum_congr rfl fun i _ => ?_))
  · rw [← add_mul,← mul_add,share_add,mul_one]
  rw [← add_mul,field_add]

def amp (S : Finset Site) := mean S (upper u)

theorem continuous_amp (S : Finset Site) : Continuous (amp u S) :=
  continuous_mean (continuous_upper u) S

theorem amp_pos (S : Finset Site) (σ : Config) : 0 < amp u S σ :=
  mean_pos (continuous_upper u) (upper_pos u) S σ

theorem dens_amp {S : Finset Site} (h₁ : flat (layer n) ⊆ S) (h₂ : ∀ x ∈ S, 0 ≤ x 0)
    (σ : Config) : u.law.dens S σ = amp u S σ * amp u (flat (layer n)) σ := by
  let C := (box n).filter fun i => 0 < i 0
  let T := flat (layer n)
  let h : Cut.Factors u.law.f C T :=
    ⟨upper u,fun τ => upper u (reflect τ),continuous_upper u,
      (continuous_upper u).comp continuous_reflect,upper_pos u,fun _ => upper_pos u _,by
        intro τ ρ he
        refine upper_depends u fun i hi => he i ?_
        obtain ⟨hb,ht⟩ := mem_high.mp hi
        rcases ht.eq_or_lt with ht|ht
        · exact mem_union_right _ (mem_layer.mpr ⟨hb,ht.symm⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨hb,ht⟩),by
        intro τ ρ he
        refine upper_depends u fun i hi => he (fold i) fun hc => ?_
        have := (mem_high.mp hi).2
        have := (mem_filter.mp hc).2
        rw [fold_zero] at this
        omega,product u⟩
  refine (h.mean_eq h₁ σ).trans (congrArg (amp u S σ * ·) ?_)
  have hr (τ : Config) : upper u (reflect (blend S σ τ)) = upper u (blend T σ (reflect τ)) := by
    refine upper_depends u fun x hx => ?_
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
  change (∫ τ, upper u (reflect (blend S σ τ)) ∂haar) = _
  simp only [hr]
  have hi := integral_map (μ := haar) continuous_reflect.measurable.aemeasurable
    (f := fun τ => upper u (blend T σ τ))
    ((continuous_upper u).comp ((continuous_blend T).comp (Continuous.prodMk_right σ))).aestronglyMeasurable
  rw [reflect_preserving.map_eq] at hi
  exact hi.symm

theorem dens_layer (σ : Config) : u.law.dens (flat (layer n)) σ = amp u (flat (layer n)) σ ^ 2 := by
  rw [dens_amp u (Subset.refl _) fun _ hx => (mem_layer.mp hx).2.ge,sq]

open UniqueCFT.Entropy
open Equator.Prior.Volume (reach grow mean_depends cover_flat right_free start)

theorem factor {Z A B : Finset Sweep.Site} {T : Finset Site} (c : Equator.Prior.Cut n Z A B T) :
    ∃ f g : Config → ℝ, Continuous f ∧ Continuous g ∧ (∀ σ, 0 < f σ) ∧
    (∀ σ, 0 < g σ) ∧ DependsOn f ((flat Z ∪ flat A ∪ T : Finset Site) : Set Site) ∧
    DependsOn g ((flat Z ∪ flat B ∪ T : Finset Site) : Set Site) ∧
    ∀ σ, amp u (flat (layer n) ∪ T) σ = f σ * g σ := by
  let C := reach n A (flat Z ∪ T)
  let R := flat (layer n) ∪ T
  have hs : Nonempty (Cut.Factors (upper u) C (flat Z ∪ T)) := by
    refine Cut.factors (E := internalBonds (box n)) (J := fun e => betaChi * share e)
      (Λ := box n) (b := field u) (normal_pos u) (fun _ => rfl) fun e he hs ht => ?_
    obtain ⟨h₁,h₂⟩ := high_ends he hs
    have hn (x y : Site) (hx : x ∈ C) (hy : y ∈ high n) (ha : Equator.Prior.Adjacent x y) :
        x ∈ C ∪ (flat Z ∪ T) ∧ y ∈ C ∪ (flat Z ∪ T) := by
      refine ⟨mem_union_left _ hx,?_⟩
      by_cases hm : y ∈ flat Z ∪ T
      · exact mem_union_right _ hm
      exact mem_union_left _ (grow c hx hy hm ha)
    rcases ht with ht|ht
    · exact hn _ _ ht h₂ ⟨e.2,Or.inl rfl⟩
    exact (hn _ _ ht h₁ ⟨e.2,Or.inr rfl⟩).symm
  obtain ⟨h⟩ := hs
  have hr : flat Z ∪ T ⊆ R := by unfold R; rw [cover_flat c]; grind
  refine ⟨mean R h.f,mean R h.g,continuous_mean h.cf R,continuous_mean h.cg R,
    mean_pos h.cf h.pf R,mean_pos h.cg h.pg R,?_,?_,h.mean_eq hr⟩
  · intro σ τ he
    refine mean_depends h.left R fun x hx => he x ?_
    obtain ⟨hc,hr⟩ := hx
    rcases mem_union.mp hr with hp|hp
    · rw [cover_flat c] at hp
      rcases mem_union.mp hp with hp|hp
      · exact mem_union_left _ hp
      exact (mem_union.mp hc).elim (fun hz => (right_free c hp hz).elim)
        (union_subset_union subset_union_left (Subset.refl _) ·)
    exact mem_union_right _ hp
  intro σ τ he
  refine mean_depends h.right R fun x hx => he x ?_
  obtain ⟨hc,hr⟩ := hx
  rcases mem_union.mp hr with hp|hp
  · rw [cover_flat c] at hp
    have hn : x ∉ flat A := fun ha => hc (start c ha)
    grind
  exact mem_union_right _ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude
end
