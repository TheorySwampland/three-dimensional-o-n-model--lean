module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Front

/-! The derivative in a new slot is the table of the next order on the left.
See positive/companion.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series MeasureTheory
open Report (Record)

namespace Pair

/-- Inserting the observed slot at the front of the left table. -/
def frontEquiv (r s : ℕ) : Option (Fin r ⊕ Fin s) ≃ Fin (r+1) ⊕ Fin s where
  toFun i := match i with
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr i) => .inr i
  invFun i := Sum.elim (fun j => Fin.cases none (fun j => some (.inl j)) j)
    (fun j => some (.inr j)) i
  left_inv := by
    rintro (_ | (i | i)) <;> simp
  right_inv := by
    rintro (i | i)
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · rfl

theorem front_side {r s : ℕ} (i : Option (Fin r ⊕ Fin s)) :
    side (frontEquiv r s i) = i.elim true side := by
  rcases i with _ | (i | i) <;> rfl

theorem front_pure {r s : ℕ} (B : Finset (Option (Fin r ⊕ Fin s))) :
    Table.Partition.Pure (B.map (frontEquiv r s).toEmbedding) ↔ Front B := by
  rw [Table.Partition.Pure, Front, card_map]
  refine and_congr_left fun _ => ⟨fun h i hi j hj => ?_,fun h i hi j hj => ?_⟩
  · have h1 := h _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj)
    simp only [Equiv.coe_toEmbedding,front_side] at h1
    exact h1
  · obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
    simp only [Equiv.coe_toEmbedding,front_side]
    exact h _ hx _ hy

end Pair

namespace Walk

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}

/-- The entry augmented by the observed site. -/
def prepend (z : V) (a : Entry V) : Entry V := ⟨a.1+1, Fin.cons z a.2⟩

/-- The observed site is `none` and each old slot is `some`. -/
def frontSlots (Q : V → Ω → ℝ) (z : V) (a b : Entry V) : Option (Joint a b) → Ω → ℝ :=
  fun i => i.elim (Q z) (slots Q a b)

omit [MeasurableSpace Ω] in
theorem slots_prepend (Q : V → Ω → ℝ) (z : V) (a b : Entry V) :
    slots Q (prepend z a) b ∘ (Pair.frontEquiv a.1 b.1).toEmbedding = frontSlots Q z a b := by
  funext i
  rcases i with _ | (i | i)
  · change Q ((Fin.cons z a.2 : Fin (a.1+1) → V) 0) = Q z
    rw [Fin.cons_zero]
  · change Q ((Fin.cons z a.2 : Fin (a.1+1) → V) i.succ) = Q (a.2 i)
    rw [Fin.cons_succ]
  · rfl

theorem rise_pair {Q : V → Ω → ℝ} (hQ : ∀ x, Tame μ (Q x)) (k : ℕ) (ξ : Record K)
    (z : V) (a b : Entry V) :
    lift (T.double Pair.Front (fun _ => 1) (frontSlots Q z a b) k ξ) univ =
      T.pairTable Q k ξ (prepend z a) b := by
  let e := Pair.frontEquiv a.1 b.1
  let f : Fin (a.1+1) ⊕ Fin b.1 → Ω → ℝ := slots Q (prepend z a) b
  have hf : f ∘ e.toEmbedding = frontSlots Q z a b := slots_prepend Q z a b
  have h1 : pull e.toEmbedding (T.double Table.Partition.Pure (fun _ => 1) f k ξ) =
      T.double Pair.Front (fun _ => 1) (frontSlots Q z a b) k ξ := by
    unfold double
    rw [pull_corrected e.toEmbedding Table.Partition.Pure Pair.Front Pair.front_pure,
      Low.moments_pull, Low.moments_pull, hf]
  have h2 : insert none ((univ : Finset (Joint a b)).map Function.Embedding.some) = univ := by
    ext i; cases i <;> simp
  rw [← h1, lift_apply, h2, pull, map_univ_equiv]
  exact T.double_univ k ξ hQ (prepend z a).2 b.2

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
