module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.MinorFour
public import Mathlib.Analysis.Real.Sqrt

/-! The four surviving variables of two marked occurrences. The
nonpositive determinant bounds the difference of the two diagonal
products by the transverse coefficient times half the total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open Matrix

def pairMatrix (a b c d e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,e,a,b; e,0,c,d; a,c,0,e; b,d,e,0]

theorem pairMatrix_symm (a b c d e : ℝ) : (pairMatrix a b c d e).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pairMatrix_trace (a b c d e : ℝ) : (pairMatrix a b c d e).trace = 0 := by
  simp [Matrix.trace,Fin.sum_univ_four,pairMatrix]

theorem pairMatrix_det (a b c d e : ℝ) :
    (pairMatrix a b c d e).det = (a*d - b*c)^2 - 2*e^2*(a*d+b*c) + e^4 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [pairMatrix,Fin.succAbove]
  ring

variable {a b c d e : ℝ}

theorem pairMatrix_factored (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (pairMatrix a b c d e).det =
      (e^2 - (√(a*d) + √(b*c))^2) * (e^2 - (√(a*d) - √(b*c))^2) := by
  rw [pairMatrix_det]
  conv_lhs => rw [← Real.sq_sqrt (mul_nonneg ha hd),← Real.sq_sqrt (mul_nonneg hb hc)]
  ring

theorem twice_sqrt_le_sum (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * √(a*b) ≤ a + b := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha hb)]
  nlinarith [sq_nonneg (a-b)]

theorem pairMatrix_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hh : OnePositive (pairMatrix a b c d e)) :
    4 * |a*d - b*c| ≤ 2 * e * (a+b+c+d) := by
  have h := hh.det_nonpos_four (pairMatrix_symm _ _ _ _ _) (pairMatrix_trace _ _ _ _ _)
  rw [pairMatrix_factored ha hb hc hd] at h
  have hle : |√(a*d) - √(b*c)| ≤ e := by
    apply abs_le_of_sq_le_sq _ he
    by_contra! hlt
    have hg : e^2 < (√(a*d) + √(b*c))^2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (a*d)) (Real.sqrt_nonneg (b*c))]
    exact h.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hg) (sub_neg.mpr hlt))
  have heq : a*d - b*c = (√(a*d) - √(b*c)) * (√(a*d) + √(b*c)) := by
    rw [mul_comm (_-_) (_+_),← sq_sub_sq,Real.sq_sqrt (mul_nonneg ha hd),Real.sq_sqrt (mul_nonneg hb hc)]
  have hs : 2 * (√(a*d) + √(b*c)) ≤ a + b + c + d := by
    linarith [twice_sqrt_le_sum ha hd,twice_sqrt_le_sum hb hc]
  rw [heq,abs_mul,abs_of_nonneg (show 0 ≤ √(a*d) + √(b*c) by positivity)]
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul (mul_le_mul_of_nonneg_left hle zero_le_two) hs (by positivity) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
