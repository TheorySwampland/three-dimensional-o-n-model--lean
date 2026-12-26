module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block

/-! A violation at the last index pays for every index after a witness
of the violation. Induction continues only on the prefix through that
witness, so the increments used to pay for bad indices are disjoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open scoped Classical

theorem count_mono {E F : Set ℕ} (h : E ⊆ F) (i j : ℕ) :
    count E i j ≤ count F i j := by
  refine Finset.card_le_card fun k hk => ?_
  exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hk).imp_right (fun he => h he))

theorem count_union (E F : Set ℕ) (i j : ℕ) :
    count (E ∪ F) i j ≤ count E i j + count F i j := by
  simp only [count, Set.mem_union, Finset.filter_or]
  exact Finset.card_union_le _ _

private theorem count_skip {E : Set ℕ} {n : ℕ} (hn : n ∉ E) :
    count E 0 (n+1) = count E 0 n := by
  rw [← sum_count E (Nat.zero_le n) (Nat.le_succ n)]
  simp [count, Nat.Ico_succ_singleton, hn]

theorem expensive {v : ℕ → ℝ} (hm : Monotone v) {τ : ℝ} (ht : 0 < τ) (n : ℕ) :
    τ * (count {j | ¬ Slow v τ j} 0 (n+1) : ℝ) ≤ v n - v 0 := by
  let E := {j | ¬ Slow v τ j}
  change τ * (count E 0 (n+1) : ℝ) ≤ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ∈ E
    · obtain ⟨i,hi,hv⟩ : ∃ i ≤ n, τ * ((n : ℝ) - i) < v n - v i := by
        by_contra! h
        exact hn h
      have hil : i < n := hi.lt_of_ne fun he => by
        subst i
        simp only [sub_self, mul_zero, lt_self_iff_false] at hv
      have hc : (count E (i+1) (n+1) : ℝ) ≤ (n : ℝ) - i := by
        rw [← Nat.cast_sub hi]
        exact Nat.cast_le.mpr ((count_le E _ _).trans (by omega))
      rw [← sum_count E (Nat.zero_le (i+1)) (Nat.succ_le_succ hi), Nat.cast_add, mul_add]
      exact (add_le_add (ih i hil) ((mul_le_mul_of_nonneg_left hc ht.le).trans hv.le)).trans_eq
        (by ring)
    · rw [count_skip hn]
      cases n with
      | zero => simp [count]
      | succ n => exact (ih n (Nat.lt_succ_self _)).trans (sub_le_sub (hm (Nat.le_succ n)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
