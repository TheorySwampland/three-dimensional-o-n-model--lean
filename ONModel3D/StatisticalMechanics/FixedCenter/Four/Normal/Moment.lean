module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Symmetry

/-! The two real moment generating functions combine into a bilinear
exponent in the independent complex arguments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

theorem integrable_axis (v : ℝ) (c : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (c*x)) (gaussianReal 0 v.toNNReal) := by
  refine (integrable_exp_mul_gaussianReal c.re).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [Complex.norm_exp]

theorem integral_axis (hv : 0 ≤ v) (c : ℂ) :
    (∫ x : ℝ, Complex.exp (c*x) ∂gaussianReal 0 v.toNNReal) =
      Complex.exp ((v:ℂ) * c^2/2) := by
  simpa [complexMGF, Real.coe_toNNReal v hv] using
    complexMGF_id_gaussianReal (μ := 0) (v := v.toNNReal) c

theorem mgf_prod (c d : ℂ) (p : ℝ × ℝ) :
    Complex.exp (c * Complex.measurableEquivRealProd.symm p +
      d * conj (Complex.measurableEquivRealProd.symm p)) =
      Complex.exp ((c+d)*p.1) * Complex.exp (((c-d)*Complex.I)*p.2) := by
  have hp : Complex.measurableEquivRealProd.symm p = p.1 + p.2 * Complex.I :=
    (Complex.re_add_im (Complex.measurableEquivRealProd.symm p)).symm
  rw [hp, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    ← Complex.exp_add]
  congr 1
  ring

theorem integrable_mgf (v : ℝ) (c d : ℂ) :
    Integrable (fun z => Complex.exp (c*z + d*conj z)) (gauss v 0) := by
  rw [gauss, Complex.measurableEquivRealProd.symm.measurableEmbedding.integrable_map_iff]
  simp only [Function.comp_def, mgf_prod, Complex.zero_re, Complex.zero_im]
  exact (integrable_axis v _).mul_prod (integrable_axis v _)

theorem integral_mgf (hv : 0 ≤ v) (c d : ℂ) :
    (∫ z, Complex.exp (c*z + d*conj z) ∂gauss v 0) = Complex.exp (2 * (v:ℂ)*c*d) := by
  rw [gauss, Complex.measurableEquivRealProd.symm.measurableEmbedding.integral_map]
  simp only [mgf_prod, Complex.zero_re, Complex.zero_im]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((c+d)*x))
    (fun y : ℝ => Complex.exp (((c-d)*Complex.I)*y)), integral_axis hv,
    integral_axis hv, ← Complex.exp_add, mul_pow _ Complex.I, Complex.I_sq]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
