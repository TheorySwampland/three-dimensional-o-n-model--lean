module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Count

/-! Cancellation with reciprocal starting weights,
`non-gaussianity/thin/jump.md` (9). It is the column sum over the mark
that is bounded. The opposite kernel need not agree with this one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

variable {I : Type} {K : I → I → ℝ} {i j : I} {m M : ℝ}

theorem reciprocal_second (hk : ∀ a b, 0 ≤ K a b) (s : Finset I)
    (hm : 0 < m) (hlo : ∀ x ∈ s, m ≤ K i x) (hhi : ∀ y ∈ s, (∑ x ∈ s, K x y) ≤ M) :
    m * (∑ x ∈ s, ∑ y ∈ s, (K i x)⁻¹ * (K i y)⁻¹ * (K i x * K x y * K y j)) ≤
      M * ∑ y ∈ s, K y j := by
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum _ _ M]
  refine Finset.sum_le_sum fun y hy => ?_
  have hy' := hm.trans_le (hlo y hy)
  have hi : m * (K i y)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one hy']
    exact hlo y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hhi y hy) (hk y j))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have he : (K i x)⁻¹ * K i x = 1 := inv_mul_cancel₀ (hm.trans_le (hlo x hx)).ne'
  calc
    _ = ((K i x)⁻¹ * K i x) * (m * (K i y)⁻¹) * (K x y * K y j) := by ring
    _ ≤ K x y * K y j := by
      rw [he,one_mul]
      exact mul_le_of_le_one_left (mul_nonneg (hk x y) (hk y j)) hi

/-- The zero terminal sum costs no lower bound. -/
theorem Weighted.cancel (h : Weighted K i j) (hk : ∀ a b, 0 ≤ K a b)
    (s : Finset I) (hm : 0 < m) (hM : 0 ≤ M) (hlo : ∀ x ∈ s, m ≤ K i x)
    (hhi : ∀ y ∈ s, (∑ x ∈ s, K x y) ≤ M) :
    m * (∑ x ∈ s, K x j) ≤ 4 * M * K i j := by
  have ht := h s (fun x => (K i x)⁻¹) (fun x _ => inv_nonneg.mpr (hk i x))
  have hf : (∑ x ∈ s, (K i x)⁻¹ * (K i x * K x j)) = ∑ x ∈ s, K x j := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← mul_assoc,inv_mul_cancel₀ (hm.trans_le (hlo x hx)).ne',one_mul]
  rw [hf] at ht
  have hJ : 0 ≤ ∑ x ∈ s, K x j := Finset.sum_nonneg fun x _ => hk x j
  rcases hJ.eq_or_lt with he | hp
  · rw [← he,mul_zero]
    exact mul_nonneg (by positivity) (hk _ _)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_left ht hm.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (reciprocal_second hk s hm hlo hhi)
    (mul_nonneg (by norm_num) (hk i j))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
