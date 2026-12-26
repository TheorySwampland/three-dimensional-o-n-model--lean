module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Segment

/-! Deterministic cuts of the reporting schedule. Insert a cut before a step, so each segment
contains all steps from its left end up to but excluding its right end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open Finset

variable {K k l : ℕ}

/-- Additional cuts. The first and the last times are included automatically. -/
structure Mesh (K : ℕ) where
  cut : Finset ℕ

namespace Mesh

variable (M : Mesh K)

def starts : Finset ℕ := {i ∈ insert 0 M.cut | i < K}

abbrev Index := ↥M.starts

theorem count : M.starts.card ≤ M.cut.card + 1 :=
  (card_filter_le _ _).trans (card_insert_le _ _)

def next (i : M.Index) : ℕ :=
  {j ∈ insert K M.cut | i.val < j}.min'
    ⟨K,mem_filter.mpr ⟨mem_insert_self _ _,(mem_filter.mp i.property).2⟩⟩

theorem below (i : M.Index) : i.val < M.next i :=
  (mem_filter.mp (min'_mem _ _)).2

theorem ends (i : M.Index) : M.next i ≤ K :=
  min'_le _ _ (mem_filter.mpr ⟨mem_insert_self _ _,(mem_filter.mp i.property).2⟩)

theorem upper (i : M.Index) (h : i.val < l) (hl : l ∈ M.cut) : M.next i ≤ l :=
  min'_le _ _ (mem_filter.mpr ⟨mem_insert_of_mem hl,h⟩)

theorem lower (i : M.Index) (h : l < M.next i) (hl : l ∈ M.cut) : l ≤ i.val :=
  le_of_not_gt fun h' => h.not_ge (M.upper i h' hl)

theorem before (i j : M.Index) (h : i.val < j.val) : M.next i ≤ j.val := by
  obtain h₁ | h₁ := mem_insert.mp (mem_filter.mp j.property).1
  · omega
  · exact M.upper i h h₁

theorem single (i j : M.Index) (hi : i.val ≤ k) (hi' : k < M.next i)
    (hj : j.val ≤ k) (hj' : k < M.next j) : i = j := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact False.elim ((M.before i j h).not_gt (hj.trans_lt hi'))
  · exact Subtype.ext h
  · exact False.elim ((M.before j i h).not_gt (hi.trans_lt hj'))

theorem covered (k : Fin K) : ∃ i : M.Index, i.val ≤ k.val ∧ k.val < M.next i := by
  let D := {j ∈ insert 0 M.cut | j ≤ k.val}
  have hD : D.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,Nat.zero_le _⟩⟩
  have hl := mem_filter.mp (max'_mem D hD)
  let i : M.Index := ⟨_,mem_filter.mpr ⟨hl.1,hl.2.trans_lt k.isLt⟩⟩
  refine ⟨i,hl.2,?_⟩
  by_contra! h
  have hu : M.next i ∈ insert K M.cut := (mem_filter.mp (min'_mem _ _)).1
  have ha : M.next i ∈ M.cut := (mem_insert.mp hu).resolve_left (h.trans_lt k.isLt).ne
  exact (M.below i).not_ge (le_max' D _ (mem_filter.mpr ⟨mem_insert_of_mem ha,h⟩))

end Mesh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
