module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Quadratic

/-! The additional slot in the left group, positive/companion.md (4). In the derivative of
the correction only the constant, linear and quadratic terms on this side survive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- The additional slot `none` is on the left. -/
def Front (B : Finset (Option (I ⊕ J))) : Prop :=
  Within (fun o => o.elim true side) B ∧ #B ≤ 3

instance : DecidablePred (Front (I := I) (J := J)) := fun B => by
  unfold Front
  infer_instance

omit [DecidableEq I] [DecidableEq J] in
theorem front_map (B : Finset (I ⊕ J)) :
    Front (B.map Function.Embedding.some) ↔ Table.Partition.Pure B := by
  rw [Front, Table.Partition.Pure, card_map]
  refine and_congr_left fun _ => ⟨fun h i hi j hj =>
    h _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj),fun h i hi j hj => ?_⟩
  obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
  obtain ⟨j,hj',rfl⟩ := mem_map.mp hj
  exact h _ hi' _ hj'

theorem front_insert (B : Finset (I ⊕ J)) :
    Front (insert none (B.map Function.Embedding.some)) ↔ On true B ∧ #B ≤ 2 := by
  rw [Front, card_insert_of_notMem (none_notMem _), card_map, Nat.succ_le_succ_iff]
  refine and_congr_left fun _ => ⟨fun h i hi =>
    h _ (mem_insert_of_mem (mem_map_of_mem _ hi)) _ (mem_insert_self _ _),fun h => ?_⟩
  have h1 (i : Option (I ⊕ J)) (hi : i ∈ insert none (B.map Function.Embedding.some)) :
      i.elim true side = true := by
    rcases mem_insert.mp hi with rfl | h2
    · rfl
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp h2
      exact h _ hj
  exact fun i hi j hj => (h1 i hi).trans (h1 j hj).symm

/-- The two nonconstant orders in the derivative of the correction. -/
theorem lift_front {F : Series (Option (I ⊕ J)) ℝ} {B D : Series (I ⊕ J) ℝ} {γ σ ρ : ℝ}
    (h : B = const γ * (lift F - const ρ) + D) (h0 : lift F ∅ = ρ) (hD : D ∅ = 0) :
    const (γ * ρ + σ) + cut Table.Partition.Pure B - const γ * lift (cut Front F) =
      const σ + (grade true 1 D + grade true 2 D + grade true 3 B + low false B) := by
  ext S
  rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · have h1 : lift (cut Front F) ∅ = ρ := by
      rw [lift_apply, cut, ite_eq_left ((front_insert _).mpr ⟨fun i hi => False.elim
        (notMem_empty i hi),by simp⟩), ← lift_apply F ∅, h0]
    have h2 : Table.Partition.Pure (∅ : Finset (I ⊕ J)) := by simp [Table.Partition.Pure, Within]
    simp only [Series.sub_apply, Series.add_apply, const_mul_apply, const_apply, h1, grade, low_apply,
      cut, h2, card_empty, ite_true]
    simp
    rw [h, Series.add_apply, const_mul_apply, Series.sub_apply, h0, hD, const_apply]
    simp
  have h1 (S : Finset (I ⊕ J)) : lift (cut Front F) S =
      if On true S ∧ #S ≤ 2 then lift F S else 0 := by
    simp only [lift_apply, cut, front_insert]
  have h2 : S ≠ ∅ := (show S.Nonempty from ⟨i,hi⟩).ne_empty
  have h3 : 1 ≤ #S := card_pos.mpr ⟨i,hi⟩
  have h4 : B S = γ * lift F S + D S := by
    rw [h, Series.add_apply, const_mul_apply, Series.sub_apply, const_apply, ite_eq_right h2, sub_zero]
  simp only [Series.sub_apply, Series.add_apply, const_mul_apply, const_apply, h1, h2, ite_false,
    grade, low_apply, cut, Table.Partition.Pure, on_iff hi, h3, true_and, h4]
  cases side i <;> by_cases h5 : Within side S <;> simp [h5]
  split_ifs <;> first | omega | ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
