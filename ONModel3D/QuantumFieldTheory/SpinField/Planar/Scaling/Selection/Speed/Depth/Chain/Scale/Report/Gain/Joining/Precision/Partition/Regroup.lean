module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Component
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Regroup a signed partition function by its attached component.
The unattached objects remain free to interact with one another.
Incompatible subsets may simply be assigned weight zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {I : Type} {E : I → Finset I} {R S V W : Finset I}

theorem free_disjoint (h : W ⊆ free E R S V) : Disjoint V W :=
  disjoint_left.mpr fun _ hi hj => (mem_filter.mp (h hj)).2.2.1 hi

theorem free_contains (h : W ⊆ free E R S V) {T : Finset I}
    (ht : Attached E R T) (hs : T ⊆ V ∪ W) : T ⊆ V :=
  contains ht hs (by rw [union_sdiff_cancel_left (free_disjoint h)]; exact h)

theorem regroup {M : Type*} [AddCommMonoid M] (E : I → Finset I) (R S : Finset I)
    (f : Finset I → M) :
    ∑ T ∈ S.powerset, f T =
      ∑ V ∈ S.powerset with Attached E R V, ∑ W ∈ (free E R S V).powerset, f (V ∪ W) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨V,W⟩ h
    obtain ⟨hv,hw⟩ := mem_sigma.mp h
    exact mem_powerset.mpr (union_subset (mem_powerset.mp (mem_filter.mp hv).1)
      ((mem_powerset.mp hw).trans (filter_subset _ _)))
  · rintro ⟨V,W⟩ h ⟨T,U⟩ h' he
    obtain ⟨hv,hw⟩ := mem_sigma.mp h
    obtain ⟨ht,hu⟩ := mem_sigma.mp h'
    change V ∪ W = T ∪ U at he
    have hW : W ⊆ free E R S V := mem_powerset.mp hw
    have hU : U ⊆ free E R S T := mem_powerset.mp hu
    have he' : V = T := Subset.antisymm
      (free_contains hU (mem_filter.mp hv).2 (he ▸ subset_union_left))
      (free_contains hW (mem_filter.mp ht).2 (he.symm ▸ subset_union_left))
    subst T
    have hd := congrArg (· \ V) he
    rw [union_sdiff_cancel_left (free_disjoint hW),union_sdiff_cancel_left (free_disjoint hU)] at hd
    cases hd
    rfl
  · intro T ht
    obtain ⟨V,hv,ha,hw⟩ := exists_component E R (mem_powerset.mp ht)
    exact ⟨⟨V,T \ V⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr (hv.trans (mem_powerset.mp ht)),ha⟩,
        mem_powerset.mpr hw⟩,union_sdiff_of_subset hv⟩

theorem weighted (E : I → Finset I) (R S : Finset I) (w : I → ℝ) (f : Finset I → ℝ) :
    (∑ T ∈ S.powerset, (∏ i ∈ T, w i) * f T) =
      ∑ V ∈ S.powerset with Attached E R V, (∏ i ∈ V, w i) *
        ∑ W ∈ (free E R S V).powerset, (∏ i ∈ W, w i) * f (V ∪ W) := by
  rw [regroup E R]
  refine sum_congr rfl fun V _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun W hw => by
    rw [prod_union (free_disjoint (mem_powerset.mp hw)),mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
