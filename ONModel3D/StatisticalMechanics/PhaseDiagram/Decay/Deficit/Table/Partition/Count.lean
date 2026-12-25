module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Norm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The number of partitions, and the size of the exponential when every slot has
its own factor. slow/stratum.md and slow/stitch.md, "at most `m^m` terms". -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series

variable {J : Type} [DecidableEq J]

theorem expo_nonneg {c : Series J ℝ} {B : Finset J} (h : ∀ A ⊆ B, A.Nonempty → 0 ≤ c A) :
    0 ≤ expo c B :=
  sum_nonneg fun π _ => prod_nonneg fun A hA => h A (π.subset hA) (π.nonempty_of_mem_parts hA)

theorem expo_mono {c d : Series J ℝ} {B : Finset J} (h : ∀ A ⊆ B, A.Nonempty → 0 ≤ c A)
    (h' : ∀ A ⊆ B, A.Nonempty → c A ≤ d A) : expo c B ≤ expo d B :=
  sum_le_sum fun π _ => prod_le_prod₀
    (fun A hA => h A (π.subset hA) (π.nonempty_of_mem_parts hA))
    fun A hA => h' A (π.subset hA) (π.nonempty_of_mem_parts hA)

/-- The coefficients which are all one. -/
def ones : Series J ℝ := fun _ => 1

theorem expo_ones (B : Finset J) : expo ones B = Fintype.card (Finpartition B) := by
  simp [expo, ones]

/-- The number of partitions of a set with `n` elements is at most `n^n`. -/
theorem card_partition_le (B : Finset J) :
    (Fintype.card (Finpartition B) : ℝ) ≤ (#B : ℝ) ^ #B := by
  rw [← expo_ones]
  induction B using Finset.strongInduction with
  | H B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [expo_empty]; simp
    set D := B.erase a with hD
    have n : a ∉ D := notMem_erase a B
    have hB : B = insert a D := (insert_erase ha).symm
    have hc : #B = #D + 1 := by rw [hB, card_insert_of_notMem n]
    rw [hc, hB, expo_insert _ n, Series.mul_apply]
    calc _ ≤ ∑ S ∈ D.powerset, (1:ℝ) ^ #S * (#D : ℝ) ^ (#D - #S) := by
          refine sum_le_sum fun S hS => ?_
          have hS := mem_powerset.1 hS
          rw [slot_apply _ fun k => n (hS k), ones, one_mul, one_pow, one_mul]
          refine (ih _ (lt_of_le_of_lt sdiff_subset (erase_ssubset ha))).trans ?_
          rw [card_sdiff_of_subset hS]
          gcongr
          exact Nat.sub_le _ _
      _ = (1 + #D : ℝ) ^ #D := sum_pow_mul_eq_add_pow _ _ _
      _ ≤ _ := by
          push_cast
          rw [add_comm (1:ℝ)]
          exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) #D]) (Nat.le_succ _)

/-- A product over the slots sorted by the parts. -/
theorem prod_part {B : Finset J} (π : Finpartition B) (w : J → ℝ) :
    ∏ A ∈ π.parts, ∏ i ∈ A, w i = ∏ i ∈ B, w i := by
  conv_rhs => rw [← π.biUnion_parts]
  exact (prod_biUnion π.supIndep.pairwiseDisjoint).symm

/-- When the size of every block is at most the product of factors of its slots. -/
theorem expo_le {c : Series J ℝ} {B : Finset J} {w : J → ℝ}
    (h : ∀ A ⊆ B, A.Nonempty → 0 ≤ c A ∧ c A ≤ ∏ i ∈ A, w i) :
    expo c B ≤ (#B : ℝ) ^ #B * ∏ i ∈ B, w i := by
  have k : expo c B ≤ ∑ _π : Finpartition B, ∏ i ∈ B, w i := by
    refine sum_le_sum fun π _ => ?_
    rw [← prod_part π w]
    exact prod_le_prod₀ (fun A hA => (h A (π.subset hA) (π.nonempty_of_mem_parts hA)).1)
      fun A hA => (h A (π.subset hA) (π.nonempty_of_mem_parts hA)).2
  rw [sum_const, card_univ, nsmul_eq_mul] at k
  rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  refine k.trans (mul_le_mul_of_nonneg_right (card_partition_le B) ?_)
  have := h B subset_rfl ⟨a, ha⟩
  exact this.1.trans this.2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
