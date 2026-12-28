module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Trace

/-! From the first and second weighted visits to a bound on the
sum of ordinary legs starting from the same remaining vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge

variable {I E α β : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (T : Finset α) (P : α → I) (d : α → ℝ)
    (y : I) (F : Finset β) (Q : β → I) {m M U : ℝ}

theorem line (hd : ∀ i ∈ T, 0 ≤ d i) (hm : 0 ≤ m) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hl : ∀ i ∈ T, m ≤ ∑ v ∈ F, response G q (P i) (Q v))
    (hh : ∀ i ∈ T, ∑ v ∈ F, response G q (P i) (Q v) ≤ M)
    (hu : ∀ i ∈ T, ∑ j ∈ T, d j * response G q (P i) (P j) ≤ U) :
    m^2 * (∑ i ∈ T, d i * response G q y (P i)) ≤
      2 * (∑ v ∈ F, response G q y (Q v)) * U * M := by
  let a i := d i * response G q y (P i)
  let b i := ∑ v ∈ F, response G q (P i) (Q v)
  have ha (i) (hi : i ∈ T) : 0 ≤ a i := mul_nonneg (hd i hi) (response_nonneg ..)
  have h₁ : (∑ i ∈ T, a i) * m ≤ ∑ i ∈ T, a i * b i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hl i hi) (ha i hi)
  have h₂ : (∑ i ∈ T, ∑ j ∈ T,
      a i * (d j * response G q (P i) (P j)) * b j) ≤ (∑ i ∈ T, a i) * U * M := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hu i hi) (ha i hi)) hM)
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hh j hj)
      (mul_nonneg (ha i hi) (mul_nonneg (hd j hj) (response_nonneg ..)))
  have hp : 0 ≤ ∑ v ∈ F, response G q y (Q v) :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  rcases (Finset.sum_nonneg ha).eq_or_lt with h | h
  · change m ^ 2 * (∑ i ∈ T, a i) ≤ _
    rw [← h,mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp) hU) hM
  have he := (pow_le_pow_left₀ (mul_nonneg h.le hm) h₁ 2).trans
    ((trace_mix G q T P d y F Q hd).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ zero_le_two) hp))
  apply le_of_mul_le_mul_right _ h
  change m ^ 2 * (∑ i ∈ T, a i) * _ ≤ _
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
