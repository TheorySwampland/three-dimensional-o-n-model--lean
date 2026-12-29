module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The derivatives of an exponential polynomial -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

/-- The derivatives of an exponential polynomial are the moments of its coefficients. -/
theorem iteratedDeriv_poly_exp (P : Polynomial ℂ) {N : ℕ} (hP : P.natDegree ≤ N)
    (k : ℕ) (c : ℂ) :
    iteratedDeriv k (fun z : ℂ => P.eval (Complex.exp (c * z))) 0 =
      ∑ j ∈ Finset.range (N + 1), P.coeff j * ((j : ℂ) * c) ^ k := by
  have hexp : (fun z : ℂ => P.eval (Complex.exp (c * z))) =
      fun z => ∑ j ∈ Finset.range (N + 1),
        P.coeff j * Complex.exp (((j : ℂ) * c) * z) := by
    funext z
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP)]
    simp only [← Complex.exp_natCast_mul, mul_assoc]
  rw [hexp, iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul,
      mul_zero, Complex.exp_zero, mul_one]
  · intro j hj
    fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
