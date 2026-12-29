module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Lift

/-! Taking the real part of a quadratic reading sums two real squares.
The adjoint switches the order in the reference term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift

open UniqueCFT.Entropy Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem real_trace (ρ : Matrix I I ℝ) (X : Matrix I I ℂ) :
    (expect ρ X).re = (ρ * X.map Complex.re).trace := by
  simp only [expect,Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.map_apply,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem joint (X : Matrix I I ℂ) :
    (star X * X).map Complex.re =
      (X.map Complex.re)ᵀ * X.map Complex.re + (X.map Complex.im)ᵀ * X.map Complex.im := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.star_apply,Complex.re_sum,Complex.mul_re,Complex.star_def,
    Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,Matrix.add_apply,Matrix.transpose_apply,
    Finset.sum_add_distrib]

private theorem reference (X : Matrix I I ℂ) :
    (X * star X).map Complex.re =
      X.map Complex.re * (X.map Complex.re)ᵀ + X.map Complex.im * (X.map Complex.im)ᵀ := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.star_apply,Complex.re_sum,Complex.mul_re,Complex.star_def,
    Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,Matrix.add_apply,Matrix.transpose_apply,
    Finset.sum_add_distrib]

theorem triple_mem (ρ : Matrix (I × J) (I × J) ℝ) (X : Matrix (I × J) (I × J) ℂ) :
    triple ρ X ∈ Kosaki.matrixSet ρ := by
  refine ⟨X.map Complex.re,X.map Complex.im,?_⟩
  rw [triple,real_trace,real_trace,real_trace,joint,reference,Matrix.mul_add,Matrix.mul_add,
    trace_add,trace_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift
