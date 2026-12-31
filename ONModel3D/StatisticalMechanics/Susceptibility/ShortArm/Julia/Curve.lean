module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia.Definition
import Mathlib.Tactic

/-! The real Möbius map z/(1-2z) preserves the upper half-plane and
has derivative one at both endpoints. Its values at zero and one are
zero and minus one respectively. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia

open MvPolynomial LeeYang

variable {ι : Type*} {x y u v : ι → ℝ} {z : ℂ}

theorem denominator (hz : 0 < z.im) : 1 - 2*z ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp at hi
  linarith

theorem bend_pos (hz : 0 < z.im) : 0 < (bend z).im := by
  rw [bend, Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr (denominator hz))
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  linarith only [hz]

theorem bend_deriv (hz : 1 - 2*z ≠ 0) :
    HasDerivAt bend (1 / (1 - 2*z)^2) z := by
  have hd := (hasDerivAt_id' z).fun_div
    ((hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id' z).const_mul 2)) hz
  exact hd.congr_deriv (by simp only [Pi.sub_apply]; ring)

theorem start (x u v : ι → ℝ) : curve x u v 0 = fun i => (x i : ℂ) := by
  funext i
  simp [curve, bend]

theorem finish (he : y = x + u - v) : curve x u v 1 = fun i => (y i : ℂ) := by
  subst y
  funext i
  norm_num [curve, bend, sub_eq_add_neg]

theorem tangent (x u v : ι → ℝ) (hz : z = 0 ∨ z = 1) (i : ι) :
    HasDerivAt (fun t => curve x u v t i) (((u+v) i : ℝ) : ℂ) z := by
  have hd : HasDerivAt bend 1 z := by
    rcases hz with rfl | rfl <;> exact (bend_deriv (by norm_num)).congr_deriv (by norm_num)
  refine (((hasDerivAt_const z (x i : ℂ)).add ((hasDerivAt_id' z).mul_const (u i : ℂ))).add
    (hd.mul_const (v i : ℂ))).congr_deriv ?_
  simp

theorem curve_diff (x u v : ι → ℝ) (hz : 0 < z.im) (i : ι) :
    DifferentiableAt ℂ (fun t => curve x u v t i) z :=
  ((differentiableAt_const _).add (differentiableAt_id.mul_const _)).add
    ((bend_deriv (denominator hz)).differentiableAt.mul_const _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia
