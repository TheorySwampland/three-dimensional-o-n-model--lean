module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic.Value

/-! A cut either removes an old occurrence or leaves a new one on the
other sheet. Charge the old occurrences to the length of the word, and
the new occurrences to one weighted row of the outer field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge
open Truncate (Table cutN)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w}
    {R : Units I} {L u : ℝ} {d : ℕ} {p n s t : I → ℕ}

/-- The factor H may depend on the location of an earlier mark.
No pointwise upper bound on H is required. -/
theorem cut_negative_row (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {j : I} (hj : w j ≠ 0) {F : Table I} {c : ℝ} (hc : 0 ≤ c) {H : I → ℝ} (hH : 0 ≤ H)
    (hrow : ∑ k, R.rate v k * H k ≤ L)
    (hx : ∀ n', n' ≤ n → F p n' s t ≤ c * R.value p n' s t)
    (hy : ∀ k, v k ≠ 0 → F p n s (t + Pi.single k 1) ≤ c * R.value p n s t * R.a k * H k) :
    cutN g v j F p n s t ≤ c * R.value p n s t * R.a j * ((d : ℝ) + L) := by
  let B := c * R.value p n s t * R.a j
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hc (R.value_nonneg ..)) (R.ha j)
  have hn : Group.total n ≤ d := (Nat.le_add_right _ _).trans hf.neg
  calc
    _ ≤ ∑ k, B * ((n k : ℝ) + R.rate v k * H k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_add, mul_add]
      refine add_le_add ?_ ?_
      · by_cases hk : n k = 0
        · simp [hk]
        have hr := h.base j k
        rw [hf.target j k (.inr hj) (.inl hk), mul_one, response_comm] at hr
        have hx' := hx (n - Pi.single k 1) (fun _ => Nat.sub_le _ _)
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg _))
          (response_nonneg ..)).trans ?_
        refine (mul_le_mul_of_nonneg_right hr (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg hc (R.value_nonneg ..)))).trans_eq ?_
        unfold B
        rw [← R.value_remove_n p n s t hk]
        ac_rfl
      · by_cases hk : v k = 0
        · simp [Units.rate, hk]
        have hr := h.base j k
        rw [h.reverse j k hj hk, mul_one, response_comm] at hr
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hy k hk) (hv k))
          (response_nonneg ..)).trans ?_
        refine (mul_le_mul_of_nonneg_right hr (mul_nonneg (hv k) (mul_nonneg
          (mul_nonneg (mul_nonneg hc (R.value_nonneg ..)) (R.ha k)) (hH k)))).trans_eq ?_
        unfold B Units.rate
        ac_rfl
    _ = B * ((Group.total n : ℝ) + ∑ k, R.rate v k * H k) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Nat.cast_sum]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hn) hrow) hB

theorem cut_negative (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {j : I} (hj : w j ≠ 0) {F : Table I} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ n', n' ≤ n → F p n' s t ≤ c * R.value p n' s t)
    (hy : ∀ k, v k ≠ 0 → F p n s (t + Pi.single k 1) ≤ c * R.value p n s t * R.a k) :
    cutN g v j F p n s t ≤ c * R.value p n s t * R.a j * ((d : ℝ) + L) := by
  refine h.cut_negative_row hf hj hc (H := 1) zero_le_one ?_ hx ?_
  · simpa only [Pi.one_apply, mul_one] using h.outer.total
  · simpa only [Pi.one_apply, mul_one] using hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
