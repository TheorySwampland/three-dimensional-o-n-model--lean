module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tail

/-! The quadratic variation of a martingale on the tree of reports which stays below a level,
without trigonometric functions. The second step in the first section of
non-gaussianity/positive/coarse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open Finset Report

variable {K k : ℕ} {w : Record K → ℝ} {d u : Fin K → Record K → ℝ} {r s : ℝ}

open scoped Classical in
/-- The weight of the variation as long as the martingale stays below the level. -/
def alive (d u : Fin K → Record K → ℝ) (r : ℝ) (k : ℕ) (ξ : Record K) : ℝ :=
  if ∀ j ≤ k, |partialSum d j ξ| < r then
    Real.exp (partialSum u k ξ / (2 * r ^ 2)) * (2 * r ^ 2 - partialSum d k ξ ^ 2) else 0

theorem variation_scalar {c X v : ℝ} (hc : 0 < c) (hX : 0 ≤ X) (hX' : X ≤ c) (hv : 0 ≤ v) :
    Real.exp (v / c) * (X - v) ≤ X := by
  have h1 : X - v ≤ X * Real.exp (-(v / c)) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (v / c)) hX
    have h3 : X * (v / c) ≤ v := by
      rw [mul_div_assoc', div_le_iff₀ hc, mul_comm]
      exact mul_le_mul_of_nonneg_left hX' hv
    linarith
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (v / c)).le
  rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h4

theorem alive_step (hw : ∀ ξ, 0 ≤ w ξ) (hd : Difference w d) (hu : ∀ i : Fin K, Known i.val (u i))
    (hu' : ∀ i ξ, 0 ≤ u i ξ) (hv : ∀ (i : Fin K) ξ, u i ξ ≤ d i ξ ^ 2) (hr : 0 < r)
    (hb : ∀ i ξ, |d i ξ| ≤ r / 4) (i : Fin K) (ξ : Record K) :
    ∑ ξ' ∈ block i.val ξ, w ξ' * alive d u r (i.val + 1) ξ' ≤
      ∑ ξ' ∈ block i.val ξ, w ξ' * alive d u r i.val ξ' := by
  have hd' (j : ℕ) (hj : j ≤ i.val) : ∀ ξ' ∈ block i.val ξ,
      partialSum d j ξ' = partialSum d j ξ := fun ξ' h' =>
    known_partialSum (fun l hl => (hd.known l).mono hl) _ _ ((mem_block.mp h').symm.mono hj)
  have hU : ∀ ξ' ∈ block i.val ξ, partialSum u i.val ξ' = partialSum u i.val ξ := fun ξ' h' =>
    known_partialSum (fun j hj => (hu j).mono hj.le) _ _ (mem_block.mp h').symm
  by_cases ha : ∀ j ≤ i.val, |partialSum d j ξ| < r
  · set c := 2 * r ^ 2 with hc
    set m := partialSum d i.val ξ with hm
    set a := partialSum u i.val ξ
    have hc0 : 0 < c := by positivity
    obtain ⟨hm1, hm2⟩ := abs_lt.mp (ha i.val le_rfl)
    have h1 : ∀ ξ' ∈ block i.val ξ, w ξ' * alive d u r (i.val + 1) ξ' ≤
        Real.exp (a / c) * Real.exp (u i ξ / c) *
          (w ξ' * (c - m ^ 2 - u i ξ) - 2 * m * (w ξ' * d i ξ')) := fun ξ' h' => by
      have h2 : partialSum d (i.val + 1) ξ' = m + d i ξ' := by
        rw [partialSum_succ, hd' _ le_rfl ξ' h']
      have h3 : partialSum u (i.val + 1) ξ' = a + u i ξ := by
        rw [partialSum_succ, hU ξ' h', hu i _ _ (mem_block.mp h').symm]
      have h4 : alive d u r (i.val + 1) ξ' ≤
          Real.exp ((a + u i ξ) / c) * (c - (m + d i ξ') ^ 2) := by
        rw [alive, h2, h3]
        split_ifs
        · exact le_rfl
        · refine mul_nonneg (Real.exp_pos _).le ?_
          obtain ⟨h5, h6⟩ := abs_le.mp (hb i ξ')
          nlinarith
      have h7 : u i ξ ≤ d i ξ' ^ 2 := by
        rw [hu i _ _ (mem_block.mp h')]
        exact hv i ξ'
      refine (mul_le_mul_of_nonneg_left h4 (hw ξ')).trans ?_
      rw [add_div, Real.exp_add]
      have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (hw ξ')
        (mul_pos (Real.exp_pos (a / c)) (Real.exp_pos (u i ξ / c))).le)
      linarith
    have h9 : ∀ ξ' ∈ block i.val ξ, w ξ' * alive d u r i.val ξ' =
        w ξ' * (Real.exp (a / c) * (c - m ^ 2)) := fun ξ' h' => by
      rw [alive, ite_eq_left fun j hj => by rw [hd' j hj ξ' h']; exact ha j hj, hd' _ le_rfl ξ' h',
        hU ξ' h']
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_congr rfl h9, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_mul]
    have h10 : ∑ ξ' ∈ block i.val ξ, w ξ' * d i ξ' = 0 := hd.centred i ξ
    have h11 := variation_scalar hc0 (X := c - m ^ 2) (by nlinarith) (by linarith [sq_nonneg m])
      (hu' i ξ)
    have h12 : 0 ≤ ∑ ξ' ∈ block i.val ξ, w ξ' := Finset.sum_nonneg fun ξ' _ => hw ξ'
    rw [h10, mul_zero, sub_zero]
    have h13 := mul_le_mul_of_nonneg_left h11 (mul_nonneg h12 (Real.exp_pos (a / c)).le)
    linarith
  · have h1 (l : ℕ) (hl : i.val ≤ l) : ∀ ξ' ∈ block i.val ξ, w ξ' * alive d u r l ξ' = 0 :=
        fun ξ' h' => by
      rw [alive, ite_eq_right fun h => ha fun j hj => by
        rw [← hd' j hj ξ' h']; exact h j (hj.trans hl), mul_zero]
    rw [Finset.sum_eq_zero (h1 _ i.val.le_succ), Finset.sum_eq_zero (h1 _ le_rfl)]

open scoped Classical in
/-- The tail of the variation of a martingale which stays below the level `r`. -/
theorem variation_tail (hw : ∀ ξ, 0 ≤ w ξ) (hd : Difference w d)
    (hu : ∀ i : Fin K, Known i.val (u i)) (hu' : ∀ i ξ, 0 ≤ u i ξ)
    (hv : ∀ (i : Fin K) ξ, u i ξ ≤ d i ξ ^ 2) (hr : 0 < r) (hb : ∀ i ξ, |d i ξ| ≤ r / 4) :
    ∑ ξ with (∀ k ≤ K, |partialSum d k ξ| < r) ∧ s < ∑ i, u i ξ, w ξ ≤
      2 * Real.exp (-(s / (2 * r ^ 2))) * ∑ ξ, w ξ := by
  have h1 (k : ℕ) (hk : k ≤ K) : ∑ ξ, w ξ * alive d u r k ξ ≤ 2 * r ^ 2 * ∑ ξ, w ξ := by
    induction k with
    | zero => simp [alive, partialSum_zero, hr, Finset.mul_sum, mul_comm]
    | succ k ih =>
      exact (sum_le_of_block (alive_step hw hd hu hu' hv hr hb ⟨k, hk⟩)).trans
        (ih (Nat.le_of_succ_le hk))
  have h2 (ξ : Record K) : 0 ≤ alive d u r K ξ := by
    rw [alive]
    split_ifs with h
    · refine mul_nonneg (Real.exp_pos _).le ?_
      have := sq_lt_sq' (abs_lt.mp (h K le_rfl)).1 (abs_lt.mp (h K le_rfl)).2
      nlinarith
    · exact le_rfl
  have h3 : (Real.exp (s / (2 * r ^ 2)) * r ^ 2) *
      ∑ ξ with (∀ k ≤ K, |partialSum d k ξ| < r) ∧ s < ∑ i, u i ξ, w ξ ≤
        ∑ ξ, w ξ * alive d u r K ξ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun ξ hξ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun ξ _ _ => mul_nonneg (hw ξ) (h2 ξ))
    obtain ⟨h4, h5⟩ := (mem_filter_univ _).mp hξ
    rw [mul_comm, alive, ite_eq_left h4, partialSum_top]
    have := sq_lt_sq' (abs_lt.mp (h4 K le_rfl)).1 (abs_lt.mp (h4 K le_rfl)).2
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr ?_) (by linarith)
      (by positivity) (Real.exp_pos _).le) (hw ξ)
    exact div_le_div_of_nonneg_right h5.le (by positivity)
  have h6 := h3.trans (h1 K le_rfl)
  have h7 : 0 < r ^ 2 := by positivity
  rw [Real.exp_neg, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  refine le_of_mul_le_mul_left ?_ h7
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
