module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Partition.Sum

/-! Bundle the cumulant blocks touched by a retained endpoint into one part for the absolute position sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle

open Finset

open Finish (Pieces active mem_active subset_active)
open Price renaming coarse → cutTo

variable {ι : Type} [DecidableEq ι] {D A C H U P : Finset ι} {π : Finpartition D}

def touched (π : Finpartition D) (H : Finset ι) :=
  π.parts.filter fun P => ¬ Disjoint P H

def fixed (π : Finpartition D) (H : Finset ι) :=
  π.parts.filter fun P => Disjoint P H

def core (π : Finpartition D) (H : Finset ι) := active (touched π H)

theorem parts_eq (π : Finpartition D) (H : Finset ι) :
    π.parts = fixed π H ∪ touched π H := by
  ext P
  simp only [mem_union,fixed,touched,mem_filter]
  tauto

theorem distinct (π : Finpartition D) (H : Finset ι) : Disjoint (fixed π H) (touched π H) :=
  disjoint_left.2 fun _ hp hq => (mem_filter.1 hq).2 (mem_filter.1 hp).2

theorem mem_core {i : ι} : i ∈ core π H ↔ ∃ P ∈ touched π H, i ∈ P := mem_active

theorem core_subset (π : Finpartition D) (H : Finset ι) : core π H ⊆ D := by
  intro i hi
  obtain ⟨P,hP,hi⟩ := mem_core.1 hi
  exact π.subset (mem_filter.1 hP).1 hi

theorem subset_core (π : Finpartition D) (hh : H ⊆ D) : H ⊆ core π H := by
  intro i hi
  obtain ⟨P,hP,hk⟩ := π.exists_mem (hh hi)
  exact mem_core.2 ⟨P,mem_filter.2 ⟨hP,fun he => disjoint_left.1 he hk hi⟩,hk⟩

theorem touched_pieces (π : Finpartition D) (H : Finset ι) : Pieces (touched π H) :=
  (Pieces.parts π).subset (filter_subset _ _)

theorem outside (π : Finpartition D) (H : Finset ι) : Disjoint (active (fixed π H)) (core π H) := by
  refine disjoint_left.2 fun i hi hi' => ?_
  obtain ⟨P,hP,hk⟩ := mem_active.1 hi
  obtain ⟨Q,hQ,hq⟩ := mem_core.1 hi'
  have he := π.eq_of_mem_parts (mem_filter.1 hP).1 (mem_filter.1 hQ).1 hk hq
  exact disjoint_left.1 (distinct π H) hP (he.symm ▸ hQ)

theorem union_core (π : Finpartition D) (H : Finset ι) : active (fixed π H) ∪ core π H = D := by
  rw [core, ← Finish.active_union, ← parts_eq, Finish.active_parts]

theorem fresh (h : (core π H).Nonempty) : core π H ∉ fixed π H := by
  intro hp
  obtain ⟨i,hi⟩ := h
  exact disjoint_left.1 (outside π H) (subset_active hp hi) hi

/-- The parts not touched stay unchanged, and all the touched parts are united. -/
def join (h : (core π H).Nonempty) : Finpartition D :=
  (π.ofSubset (show fixed π H ⊆ π.parts from filter_subset _ _)
    (show (fixed π H).sup id = active (fixed π H) from by
      ext; simp only [mem_sup,mem_active,id_eq])).extend h.ne_empty (outside π H) (union_core π H)

theorem join_parts (h : (core π H).Nonempty) :
    (join h).parts = insert (core π H) (fixed π H) := rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle
end
