module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Flux

/-! The homogeneous components of a pair of third-order corrections. The cut of a product of
two components keeps exactly those on one side whose total degree is at most three.
See positive/companion.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- All slots on side `s`, left for `true` and right for `false`. -/
def On (s : Bool) (B : Finset (I ⊕ J)) : Prop := ∀ i ∈ B, side i = s

instance (s : Bool) : DecidablePred (On (I := I) (J := J) s) := fun B => by
  unfold On
  infer_instance

/-- The degree `r` part supported on one side. -/
def grade (s : Bool) (r : ℕ) (F : Series (I ⊕ J) ℝ) : Series (I ⊕ J) ℝ :=
  cut (fun B => On s B ∧ #B = r) F

/-- The linear, quadratic and cubic parts on one side. -/
def low (s : Bool) (F : Series (I ⊕ J) ℝ) : Series (I ⊕ J) ℝ :=
  grade s 1 F + grade s 2 F + grade s 3 F

omit [DecidableEq I] [DecidableEq J] in
theorem on_iff {s : Bool} {B : Finset (I ⊕ J)} {i : I ⊕ J} (hi : i ∈ B) :
    On s B ↔ Within side B ∧ side i = s := by
  refine ⟨fun h => ⟨fun j hj k hk => (h j hj).trans (h k hk).symm,h i hi⟩,
    fun h j hj => (h.1 j hj i hi).trans h.2⟩

omit [DecidableEq I] [DecidableEq J] in
theorem low_apply (s : Bool) (F : Series (I ⊕ J) ℝ) (B : Finset (I ⊕ J)) :
    low s F B = if On s B ∧ 1 ≤ #B ∧ #B ≤ 3 then F B else 0 := by
  simp only [low, grade, Series.add_apply, cut]
  by_cases h : On s B
  · simp only [h, true_and]
    split_ifs <;> first | omega | simp
  · simp [h]

omit [DecidableEq I] [DecidableEq J] in
theorem cut_eq {F : Series (I ⊕ J) ℝ} (h : F ∅ = 0) :
    cut Pure F = low true F + low false F := by
  ext B
  rw [Series.add_apply, low_apply, low_apply, cut]
  rcases B.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp [h]
  have h1 : 1 ≤ #B := card_pos.mpr ⟨i,hi⟩
  simp only [Table.Partition.Pure, on_iff hi, h1, true_and]
  cases side i <;> simp

theorem cut_product (s t : Bool) {r l : ℕ} (hr : 0 < r) (hl : 0 < l) (F G : Series (I ⊕ J) ℝ) :
    cut Pure (grade s r F * grade t l G) =
      if s = t ∧ r+l ≤ 3 then grade s r F * grade t l G else 0 := by
  ext B
  have h1 (S : Finset (I ⊕ J)) (hS : S ⊆ B) (hs : On s S ∧ #S = r)
      (ht : On t (B \ S) ∧ #(B \ S) = l) : Pure B ↔ s = t ∧ r+l ≤ 3 := by
    have h2 : #B = r+l := by rw [← hs.2, ← ht.2, card_sdiff_of_subset hS]; have := card_le_card hS; omega
    rw [Table.Partition.Pure, h2]
    refine and_congr_left fun _ => ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_eq hs.2.symm)
      obtain ⟨j,hj⟩ := card_pos.mp (hl.trans_eq ht.2.symm)
      exact (hs.1 i hi).symm.trans ((h _ (hS hi) _ (mem_sdiff.mp hj).1).trans (ht.1 j hj))
    · have h3 (i : I ⊕ J) (hi : i ∈ B) : side i = t := by
        by_cases h4 : i ∈ S
        · exact (hs.1 i h4).trans h
        · exact ht.1 i (mem_sdiff.mpr ⟨hi,h4⟩)
      exact fun i hi j hj => (h3 i hi).trans (h3 j hj).symm
  have h2 (h : ¬(Pure B ↔ s = t ∧ r+l ≤ 3)) : (grade s r F * grade t l G) B = 0 := by
    rw [Series.mul_apply]
    refine sum_eq_zero fun S hS => ?_
    by_cases hs : On s S ∧ #S = r
    · have ht : ¬(On t (B \ S) ∧ #(B \ S) = l) := fun ht => h (h1 S (mem_powerset.mp hS) hs ht)
      simp only [grade, cut, ht, ite_false, mul_zero]
    · simp only [grade, cut, hs, ite_false, zero_mul]
  rw [cut]
  split_ifs <;> first | rfl | exact h2 (by tauto) | exact (h2 (by tauto)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
