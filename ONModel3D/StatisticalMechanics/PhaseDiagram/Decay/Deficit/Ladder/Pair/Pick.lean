module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Form
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Part
public import Mathlib.Data.Finset.Sum

/-! Identifying the choices of new slots in the product of two series with the ordered
selections used for the weighted insertion operators. See positive/insert.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Pick)

namespace Insert.Pick

variable {d k : ℕ} (S : Pick d k)

/-- The selected slots in increasing order. -/
def fresh : Fin d ↪ Fin (d+k) :=
  ⟨fun i => S.equiv (.inl i), fun _ _ h => Sum.inl_injective (S.equiv.injective h)⟩

theorem fresh_map : univ.map S.fresh = S.1 := by
  ext i
  obtain ⟨j,rfl⟩ := S.equiv.surjective i
  rcases j with j | j
  · exact iff_of_true (mem_map_of_mem S.fresh (mem_univ j)) (S.equiv_inl_mem j)
  · refine iff_of_false (fun h => ?_) (S.equiv_inr_notMem j)
    obtain ⟨x,_,hx⟩ := mem_map.mp h
    exact S.equiv_inr_notMem j (hx ▸ S.equiv_inl_mem x)

theorem old_map : univ.map S.old = S.1ᶜ := by
  ext i
  obtain ⟨j,rfl⟩ := S.equiv.surjective i
  rcases j with j | j
  · refine iff_of_false (fun h => ?_) (not_not.mpr (S.equiv_inl_mem j) ∘ mem_compl.mp)
    obtain ⟨x,_,hx⟩ := mem_map.mp h
    exact S.equiv_inr_notMem x (hx.symm ▸ S.equiv_inl_mem j)
  · exact iff_of_true (mem_map_of_mem S.old (mem_univ j)) (mem_compl.mpr (S.equiv_inr_notMem j))

/-- The embedding of an empty set of slots. -/
def empty (s : ℕ) : Fin 0 ↪ Fin s := ⟨Fin.elim0, fun i => i.elim0⟩

theorem fresh_pair {s : ℕ} :
    univ.map (S.fresh.sumMap (empty s)) = S.1.map Function.Embedding.inl := by
  rw [← S.fresh_map, map_map]
  ext x
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨i | i,hi⟩
    · exact ⟨i,hi⟩
    · exact i.elim0
  · rintro ⟨i,hi⟩
    exact ⟨.inl i,hi⟩

theorem old_pair {s : ℕ} :
    univ.map (S.old.sumMap (Function.Embedding.refl (Fin s))) =
      univ \ S.1.map Function.Embedding.inl := by
  ext x
  rcases x with x | x
  · have h1 : Sum.inl x ∈ univ.map (S.old.sumMap (Function.Embedding.refl (Fin s))) ↔
        x ∈ univ.map S.old := by
      simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i | i,hi⟩
        · exact ⟨i,Sum.inl.inj hi⟩
        · cases hi
      · rintro ⟨i,hi⟩
        exact ⟨.inl i,congrArg Sum.inl hi⟩
    rw [h1, S.old_map]
    simp
  · exact iff_of_true (mem_map_of_mem (S.old.sumMap (Function.Embedding.refl _))
      (mem_univ (.inr x))) (by simp)

end Insert.Pick

namespace Pair

variable {I J : Type}

theorem inl_toLeft {B : Finset (I ⊕ J)} (h : On true B) :
    B.toLeft.map Function.Embedding.inl = B := by
  ext x
  rcases x with x | x
  · simp
  · have h1 : Sum.inr x ∉ B := fun hx => Bool.false_ne_true (h _ hx)
    simp [h1]

theorem on_inl (A : Finset I) : On true (A.map (Function.Embedding.inl : I ↪ I ⊕ J)) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  rfl

theorem card_le_left [Fintype I] {B : Finset (I ⊕ J)} (h : On true B) :
    #B ≤ Fintype.card I := by
  rw [← inl_toLeft h, card_map]
  exact card_le_univ _

/-- The left subsets of size `d` are precisely the `Pick d k` used in the insertion. -/
theorem sum_picks {d k s : ℕ} (F : Finset (Fin (d+k) ⊕ Fin s) → ℝ) :
    ∑ B ∈ (univ : Finset (Fin (d+k) ⊕ Fin s)).powerset with On true B ∧ #B = d, F B =
      ∑ S : Pick d k, F (S.1.map Function.Embedding.inl) := by
  symm
  refine sum_bij (fun S _ => S.1.map Function.Embedding.inl)
    (fun S _ => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),on_inl _, by rw [card_map, S.2]⟩)
    (fun S _ T _ h => Subtype.ext (map_injective _ h)) ?_ (fun _ _ => rfl)
  intro B hB
  have h := (mem_filter.mp hB).2
  have h1 : #B.toLeft = d := by rw [← card_map (f := (Function.Embedding.inl : Fin (d+k) ↪
    Fin (d+k) ⊕ Fin s)), inl_toLeft h.1, h.2]
  exact ⟨⟨B.toLeft,h1⟩,mem_univ _,inl_toLeft h.1⟩

end Pair

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
