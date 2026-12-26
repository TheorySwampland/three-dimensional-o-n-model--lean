module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Specialize.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Reindex

/-! Specialize the four sources so that the three surviving edge
products are r, t and s. A single fixed negative short leg yields the
slope in s times the positive long source, the imaginary unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable

variable {d : ℕ} {F : Data Bool}

private theorem paired (s : ℂ) : Complex.I * (-Complex.I * s) = s := by
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private theorem middle {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    Complex.I * t / r * (-Complex.I * r) = t := by
  rw [div_mul_eq_mul_div, mul_mul_mul_comm, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr)]

theorem Strip.series_value (h : Strip d F) {r : ℝ} (hr : r ≠ 0) (t : ℝ) (s : ℂ) :
    series d F Complex.I (-Complex.I * r) (Complex.I * t / r) (-Complex.I * s) [] [] =
      triangle d (power F r t s) := by
  have he := series_box d F Complex.I (-Complex.I * r) (Complex.I * t / r) (-Complex.I * s) 0
  rw [List.replicate_zero, h.reindex] at he
  refine he.trans (congrArg (triangle d) ?_)
  funext j m n
  rw [ite_eq_left (Nat.zero_le m), Nat.sub_zero]
  exact h.term_value (paired r) (middle hr t) (paired s) j m n

theorem Strip.series_derivative (h : Strip d F) {r : ℝ} (hr : r ≠ 0) (t : ℝ) (s : ℂ) :
    series d F Complex.I (-Complex.I * r) (Complex.I * t / r) (-Complex.I * s) [] [false] =
      Complex.I * triangle d (slope F r t s) := by
  have he := series_box d F Complex.I (-Complex.I * r) (Complex.I * t / r) (-Complex.I * s) 1
  rw [List.replicate_succ, List.replicate_zero, h.reindex] at he
  refine he.trans ?_
  simp only [triangle, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => h.term_derivative (paired r) (middle hr t) (paired s) j m n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
