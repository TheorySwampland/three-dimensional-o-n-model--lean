module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Exchange

/-! The window row sum controls the weighted four-leg expression.
The comparison with the other endpoint is made only for the labels
kept after the two deletions in `twoleg/jump.md` (7). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge Scaling.Thermal.Length.Arrival

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (y v : I) (T : Finset α) (P : α → I)
    {D U : ℝ}

private theorem pair_bound
    (hv : 0 < ∑ i ∈ T, response G q v (P i))
    (hd : ∀ i ∈ T, T.card * response G q v (P i) ≤ D * ∑ j ∈ T, response G q v (P j))
    (i j : α) (hi : i ∈ T) (hj : j ∈ T) :
    T.card * four G y v (P i) (P j) q ≤
      D * ((∑ w ∈ T, four G y v (P i) (P w) q) +
        (∑ w ∈ T, four G y v (P j) (P w) q)) := by
  have hs := Finset.sum_le_sum (s := T) (fun w _ => exchange G q y v (P i) (P j) (P w))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
  have hn (k : α) : 0 ≤ ∑ w ∈ T, four G y v (P k) (P w) q :=
    Finset.sum_nonneg fun _ _ => four_nonneg ..
  apply le_of_mul_le_mul_right _ hv
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) T.card),
    mul_le_mul_of_nonneg_left (hd j hj) (hn i), mul_le_mul_of_nonneg_left (hd i hi) (hn j)]

omit [DecidableEq I] in
private theorem row_sum {c : α → ℝ} (hn : ∀ i, 0 ≤ c i)
    (hu : ∀ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) ≤ U * T.card) :
    (∑ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) * (c i + c j)) ≤
      2 * (U * T.card * ∑ i ∈ T, c i) := by
  have hs : (∑ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) * c i) ≤
      U * T.card * ∑ i ∈ T, c i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hu i hi) (hn i)
  simp only [mul_add, Finset.sum_add_distrib]
  rw [two_mul]
  refine add_le_add hs ?_
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) hs
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg (· * c j) (response_comm ..)

theorem weighted (hT : T.Nonempty) (hD : 0 ≤ D)
    (hu : ∀ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) ≤ U * T.card)
    (hv : 0 < ∑ i ∈ T, response G q v (P i))
    (hd : ∀ i ∈ T, T.card * response G q v (P i) ≤ D * ∑ j ∈ T, response G q v (P j)) :
    (∑ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) * four G y v (P i) (P j) q) ≤
      2 * D * U * ∑ i ∈ T, ∑ j ∈ T, four G y v (P i) (P j) q := by
  let c i := ∑ w ∈ T, four G y v (P i) (P w) q
  have hn (i : α) : 0 ≤ c i := Finset.sum_nonneg fun _ _ => four_nonneg ..
  have he := row_sum G q T P hn hu
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hT.card_pos)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he hD).trans_eq ?_)
  · rw [Finset.mul_sum, Finset.mul_sum _ _ D]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum, Finset.mul_sum _ _ D]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_left_comm, mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (pair_bound G q y v T P hv hd i j hi hj) (response_nonneg ..)
  unfold c
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
