module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Limit
import Mathlib.Tactic

/-! The two first derivatives are limits of real ratios. Taking the norm
before passing to the limit therefore gives the squared real difference
on each approximant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response

open MeasureTheory MvPolynomial Filter LeeYang
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N}
    {x y w e : Axis I N → ℝ} {P : ℕ → MvPolynomial (Axis I N) ℝ}
    {H : (I → Spin N) → ℝ} {f g : (I → Spin N) → ℂ}

theorem Endpoint.transfer (hx : Endpoint P x w e a H f) (hy : Endpoint P y w e a H g)
    (h : ∀ᶠ n in atTop, eval x (P n) ≠ 0 → eval y (P n) ≠ 0 →
      (eval y (dir w (P n)) / eval y (P n) - eval x (dir w (P n)) / eval x (P n))^2 ≤
        Julia.curvature (P n) x w e * Julia.curvature (P n) y w e) :
    ‖avg H g (signal a w) - avg H f (signal a w)‖ ^ 2 ≤
      (curve H f (signal a w) (signal a e)).re * (curve H g (signal a w) (signal a e)).re := by
  refine le_of_tendsto_of_tendsto ((hy.slope.sub hx.slope).norm.pow 2)
    (hx.hessian.mul hy.hessian) ?_
  filter_upwards [h,hx.nonzero,hy.nonzero] with n hn hnx hny
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    using hn hnx hny

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response
end
