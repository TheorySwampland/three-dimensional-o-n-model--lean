module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia.Curve
import Mathlib.Tactic

/-! At either endpoint the derivative of a polynomial along the curve
is its real directional derivative along the sum of the two directions.
The derivative of the ratio is the mixed curvature at that endpoint. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia

open MvPolynomial LeeYang

variable {ι : Type*} {z : ℂ} {γ : ℂ → ι → ℂ}

theorem eval_diff (P : MvPolynomial ι ℝ)
    (h : ∀ i, DifferentiableAt ℂ (fun t => γ t i) z) :
    DifferentiableAt ℂ (fun t => complexEval (γ t) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [complexEval, eval₂_C]; exact differentiableAt_const _
  | add P Q hp hq => simp only [complexEval, eval₂_add]; exact hp.add hq
  | mul_X P i hp => simp only [complexEval, eval₂_mul, eval₂_X]; exact hp.mul (h i)

variable [Fintype ι] {x y u v w e : ι → ℝ} {P : MvPolynomial ι ℝ}

theorem eval_deriv (P : MvPolynomial ι ℝ)
    (h : ∀ i, HasDerivAt (fun t => γ t i) (e i : ℂ) z) :
    HasDerivAt (fun t => complexEval (γ t) P) (complexEval (γ z) (dir e P)) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [complexEval, dir_C, eval₂_zero, eval₂_C]
    exact hasDerivAt_const _ _
  | add P Q hp hq =>
    simp only [complexEval, dir_add, eval₂_add]
    exact hp.add hq
  | mul_X P i hp =>
    simp only [complexEval, dir_mul, dir_X, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
      Complex.ofRealHom_eq_coe]
    exact hp.fun_mul (h i)

theorem ratio_value (he : curve x u v z = fun i => (y i : ℂ)) (P : MvPolynomial ι ℝ)
    (w : ι → ℝ) :
    ratio P x w u v z = -(eval y (dir w P) / eval y P : ℝ) := by
  simp only [ratio, he, complexEval, eval₂_ofReal, Complex.ofReal_div]

theorem ratio_deriv (he : curve x u v z = fun i => (y i : ℂ)) (hz : z = 0 ∨ z = 1)
    (hy : eval y P ≠ 0) (w : ι → ℝ) :
    HasDerivAt (ratio P x w u v) (curvature P y w (u+v) : ℂ) z := by
  have h₀ : complexEval (curve x u v z) P ≠ 0 := by
    rw [he, complexEval, eval₂_ofReal]
    exact Complex.ofReal_ne_zero.mpr hy
  have hd (Q : MvPolynomial ι ℝ) := eval_deriv Q (tangent x u v hz)
  refine ((hd (dir w P)).fun_div (hd P) h₀).fun_neg.congr_deriv ?_
  simp only [he, complexEval, eval₂_ofReal, curvature, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hy]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia
