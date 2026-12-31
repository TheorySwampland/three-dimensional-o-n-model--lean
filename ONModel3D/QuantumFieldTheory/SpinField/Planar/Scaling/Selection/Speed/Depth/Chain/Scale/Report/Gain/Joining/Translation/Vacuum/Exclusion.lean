module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Marked

/-! A free component is exactly a component whose union of parent cells avoids the enlarged mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

open Joining.Precision.Partition (free)

variable {I X : Type} {H : Gas X} {S : Finset I} {U : I → Finset X}
    {P : Finset X} {i : I}

def hits (H : Gas X) (U : I → Finset X) (S : Finset I) (P : Finset X) :=
  S.filter fun i => ¬ H.Apart (U i) P

def edges (H : Gas X) (U : I → Finset X) (S : Finset I) (i : I) := hits H U S (U i)

def distant (H : Gas X) (S : Finset (Finset X)) (P : Finset X) :=
  S.filter fun u => H.Apart u P

theorem edge_hit (hn : ∀ i ∈ S, (U i).Nonempty) :
    ∀ i ∈ S, ∀ j ∈ S, (touch H U).clash i j → j ∈ edges H U S i := by
  intro i hi j hj he
  refine mem_filter.mpr ⟨hj,fun hh => ?_⟩
  rcases he with rfl|he
  · obtain ⟨x,hx⟩ := hn i hi
    exact hh x hx x hx (H.self x)
  exact he hh.flip

theorem free_iff (hn : ∀ i ∈ S, (U i).Nonempty) (b : Finset I) :
    i ∈ free (edges H U S) (hits H U S P) S b ↔
      i ∈ S ∧ H.Apart (U i) (P ∪ b.biUnion U) := by
  rw [free,mem_filter]
  constructor
  · rintro ⟨hi,hp,_,hb⟩
    refine ⟨hi,fun x hx y hy he => ?_⟩
    rcases mem_union.mp hy with h|h
    · exact hp (mem_filter.mpr ⟨hi,fun hu => hu x hx y h he⟩)
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp h
    exact hb j hj (mem_filter.mpr ⟨hi,fun hu => hu x hx y hy he⟩)
  rintro ⟨hi,ha⟩
  refine ⟨hi,fun hp => (mem_filter.mp hp).2 (ha.restrict Subset.rfl subset_union_left),
    fun hb => ?_,fun j hj he => ?_⟩
  · obtain ⟨x,hx⟩ := hn i hi
    exact ha x hx x (mem_union_right _ (mem_biUnion.mpr ⟨i,hb,hx⟩)) (H.self x)
  exact (mem_filter.mp he).2 (ha.restrict Subset.rfl
    ((subset_biUnion_of_mem U hj).trans subset_union_right))

theorem mem_over {J : Type} {π : I → J} {t : Finset J} :
    i ∈ over S π t ↔ i ∈ S ∧ π i ∈ t := mem_filter

theorem mem_labels {J : Type} {π : I → J} (hi : i ∈ S) : π i ∈ labels π S :=
  mem_image_of_mem π hi

theorem pieces_free (hn : ∀ i ∈ S, (U i).Nonempty) (b : Finset I) :
    pieces (touch H U) (free (edges H U S) (hits H U S P) S b) =
      over (pieces (touch H U) S) (fun v => v.biUnion U)
        (distant H (labels (fun v : Finset I => v.biUnion U) (pieces (touch H U) S))
          (P ∪ b.biUnion U)) := by
  ext v
  rw [pieces,mem_filter,mem_powerset,mem_over,distant,mem_filter]
  constructor
  · rintro ⟨hv,hc⟩
    have hx : v ∈ pieces (touch H U) S :=
      mem_filter.mpr ⟨mem_powerset.mpr (hv.trans (filter_subset ..)),hc⟩
    refine ⟨hx,mem_labels hx,?_⟩
    intro x hx y hy
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact ((free_iff hn b).mp (hv hi)).2 x hx y hy
  rintro ⟨hv,_,ha⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hv
  refine ⟨fun i hi => (free_iff hn b).mpr ⟨mem_powerset.mp hs hi,?_⟩,hc⟩
  exact ha.restrict (subset_biUnion_of_mem _ hi) Subset.rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
