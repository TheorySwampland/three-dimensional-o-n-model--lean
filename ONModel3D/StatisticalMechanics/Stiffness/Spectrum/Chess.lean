module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Pattern

/-! The signs of a chess board on a periodic section. They change under a
translation by one cell, and few bonds join sites of opposite signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open FixedCenter.Large.Charge

variable {q M : ℕ} [NeZero M]

/-- The sign of the cell of a site. -/
def chess (q : ℕ) (x : ZMod M × ZMod M) : ℝ := if colour q x.1 = colour q x.2 then 1 else -1

omit [NeZero M] in
theorem chess_cases (x : ZMod M × ZMod M) : chess q x = 1 ∨ chess q x = -1 := by
  unfold chess
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [NeZero M] in
theorem chess_sq (x : ZMod M × ZMod M) : chess q x ^ 2 = 1 := by
  rcases chess_cases (q := q) x with h | h <;> rw [h] <;> norm_num

theorem chess_shift (hq : 0 < q) (hM : 2 * q ∣ M) (x : ZMod M × ZMod M) :
    chess q (x + ((q : ZMod M), 0)) = -chess q x ∧
      chess q (x + (0, (q : ZMod M))) = -chess q x := by
  have h1 := colour_lt hq x.1
  have h2 := colour_lt hq x.2
  have e1 : colour q (x + ((q : ZMod M), 0)).1 = 1 - colour q x.1 := colour_shift hq hM x.1
  have e2 : colour q (x + ((q : ZMod M), 0)).2 = colour q x.2 := by
    change colour q (x.2 + 0) = _
    rw [add_zero]
  have e3 : colour q (x + (0, (q : ZMod M))).1 = colour q x.1 := by
    change colour q (x.1 + 0) = _
    rw [add_zero]
  have e4 : colour q (x + (0, (q : ZMod M))).2 = 1 - colour q x.2 := colour_shift hq hM x.2
  unfold chess
  rw [e1, e2, e3, e4]
  by_cases h : colour q x.1 = colour q x.2
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_left (by omega), ite_eq_left (by omega), neg_neg]
    exact ⟨rfl, rfl⟩

/-- The number of the last positions of the cells along one direction. -/
theorem sum_last (hq : 0 < q) (hM : q ∣ M) :
    ∑ x : ZMod M, (if x.val % q + 1 = q then (1:ℝ) else 0) = M / q := by
  obtain ⟨s, rfl⟩ := hM
  rw [sum_val fun k => if k % q + 1 = q then (1:ℝ) else 0,
    sum_periodic (fun p => if p + 1 = q then (1:ℝ) else 0)]
  have h : ∑ p ∈ Finset.range q, (if p + 1 = q then (1:ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (q - 1)]
    · rw [ite_eq_left (by omega)]
    · intro p _ hp
      rw [ite_eq_right (by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [h, mul_one, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]

/-- Few bonds of a section join opposite signs. -/
theorem sum_opposite (hq : 0 < q) (hM : 2 * q ∣ M) :
    ∑ e : (ZMod M × ZMod M) × Fin 2,
      (if chess q e.1 = chess q (sectionTarget M e) then (0:ℝ) else 1) ≤ 2 * M ^ 2 / q := by
  have h0 (x : ZMod M × ZMod M) :
      (if chess q x = chess q (sectionTarget M (x, 0)) then (0:ℝ) else 1) ≤
        if x.1.val % q + 1 = q then 1 else 0 := by
    by_cases h : x.1.val % q + 1 = q
    · rw [ite_eq_left h]
      split_ifs <;> norm_num
    · have he : chess q (sectionTarget M (x, 0)) = chess q x := by
        change chess q (x.1 + 1, x.2) = _
        unfold chess
        rw [colour_next hq hM x.1 h]
      rw [he, ite_eq_left rfl, ite_eq_right h]
  have h1 (x : ZMod M × ZMod M) :
      (if chess q x = chess q (sectionTarget M (x, 1)) then (0:ℝ) else 1) ≤
        if x.2.val % q + 1 = q then 1 else 0 := by
    by_cases h : x.2.val % q + 1 = q
    · rw [ite_eq_left h]
      split_ifs <;> norm_num
    · have he : chess q (sectionTarget M (x, 1)) = chess q x := by
        change chess q (x.1, x.2 + 1) = _
        unfold chess
        rw [colour_next hq hM x.2 h]
      rw [he, ite_eq_left rfl, ite_eq_right h]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  refine (Finset.sum_le_sum fun x _ => add_le_add (h0 x) (h1 x)).trans_eq ?_
  have hl := sum_last (M := M) hq ((Nat.dvd_mul_left q 2).trans hM)
  let g (y : ZMod M) : ℝ := if y.val % q + 1 = q then 1 else 0
  change ∑ x : ZMod M × ZMod M, (g x.1 + g x.2) = _
  change ∑ y, g y = _ at hl
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hl]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
