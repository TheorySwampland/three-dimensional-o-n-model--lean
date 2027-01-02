module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Branch.Cluster

/-! Partition all active sets according to their attached part. The remaining choices have no edge from the retained set and can be summed in their original order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch

open Finset
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {L A S : Finset Site}

def remote (N : Site → Finset Site) (L S A : Finset Site) :=
  S \ (A ∪ rim N L A)

theorem remote_disjoint (N : Site → Finset Site) (L S A : Finset Site) :
    Disjoint (remote N L S A) A :=
  disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_union_left _ hj)

theorem add_back (hA : A ∈ groups N L S) {U : Finset Site} (hU : U ⊆ remote N L S A) :
    U ∪ A ⊆ S ∧ core N L (U ∪ A) = A := by
  obtain ⟨hs,ha⟩ := mem_groups.mp hA
  refine ⟨union_subset (hU.trans sdiff_subset) hs,core_unique ha subset_union_right ?_⟩
  refine disjoint_left.mpr fun i hi hj => ?_
  rcases mem_union.mp hi with hu|hu
  · exact (mem_sdiff.mp (hU hu)).2 (mem_union_right _ hj)
  exact (mem_sdiff.mp hj).2 hu

theorem remove_core {Y : Finset Site} (hy : Y ⊆ S) (he : core N L Y = A) :
    Y \ A ⊆ remote N L S A := by
  rintro i hi
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨hy h,fun hh => ?_⟩
  have hd := core_closed N L Y
  rw [he] at hd
  exact disjoint_left.mp hd h ((mem_union.mp hh).resolve_left h')

theorem fiber (hA : A ∈ groups N L S) (f : Finset Site → ℝ) :
    (∑ Y ∈ S.powerset with core N L Y = A, f Y) =
      ∑ U ∈ (remote N L S A).powerset, f (U ∪ A) := by
  symm
  refine sum_bij (fun U _ => U ∪ A) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro U hu
    obtain ⟨h,k⟩ := add_back hA (mem_powerset.mp hu)
    exact mem_filter.mpr ⟨mem_powerset.mpr h,k⟩
  · intro U hu W hw he
    have hh (Z : Finset Site) (hz : Z ∈ (remote N L S A).powerset) :
        (Z ∪ A) \ A = Z := by
      ext i
      rw [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,fun h =>
        ⟨Or.inl h,disjoint_left.mp (remote_disjoint N L S A) (mem_powerset.mp hz h)⟩⟩
    exact (hh U hu).symm.trans ((congrArg (· \ A) he).trans (hh W hw))
  intro Y hy
  obtain ⟨hs,he⟩ := mem_filter.mp hy
  have h := core_subset N L Y
  rw [he] at h
  exact ⟨Y \ A,mem_powerset.mpr (remove_core (mem_powerset.mp hs) he),
    sdiff_union_of_subset h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch
end
