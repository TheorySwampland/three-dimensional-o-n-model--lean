module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The uniform logarithmic remainder in embedding/polynomial.md, lines 62–73.
Adding the quadratic error and subtracting the linear term gives a convex
function with a minimum at zero, including for negative displacements. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Set

private theorem log_curvature_lower {f g h b G H : ℝ} (hb : 0 < b)
    (hf : b ≤ f) (hg : |g| ≤ G) (hh : |h| ≤ H) :
    0 ≤ (h * f - g * g) / f^2 + (H / b + (G / b)^2) := by
  have hp := hb.trans_le hf
  have h₁ : |g / f| ≤ G / b := by
    rw [abs_div, abs_of_pos hp]
    exact div_le_div₀ ((abs_nonneg _).trans hg) hg hb hf
  have h₂ : |h / f| ≤ H / b := by
    rw [abs_div, abs_of_pos hp]
    exact div_le_div₀ ((abs_nonneg _).trans hh) hh hb hf
  have he : (h * f - g * g) / f^2 = h / f - (g / f)^2 := by
    field_simp
  rw [he]
  linarith only [(abs_le.mp h₂).1, sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2]

theorem log_taylor_lower {f g h : ℝ → ℝ} {b G H : ℝ}
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    (hb : 0 < b) (hf : ∀ x, b ≤ f x) (hg : ∀ x, |g x| ≤ G) (hh : ∀ x, |h x| ≤ H)
    (u : ℝ) :
    u * (g 0 / f 0) - (H / b + (G / b)^2) * u^2 / 2 ≤ Real.log (f u) - Real.log (f 0) := by
  let C := H / b + (G / b)^2
  let F := fun x => Real.log (f x) + C * x^2 / 2 - x * (g 0 / f 0)
  let D := fun x => g x / f x + C * x - g 0 / f 0
  have hp (x) := (hb.trans_le (hf x)).ne'
  have dF (x) : HasDerivAt F (D x) x := by
    have dq : HasDerivAt (fun y : ℝ => C * y^2 / 2) (C * x) x := by
      convert (((hasDerivAt_id' x).pow 2).const_mul C).div_const 2 using 1
      ring
    simpa only [one_mul] using! (((df x).log (hp x)).add dq).sub
      ((hasDerivAt_id' x).mul_const (g 0 / f 0))
  have dD (x) : HasDerivAt D ((h x * f x - g x * g x) / (f x)^2 + C) x := by
    simpa only [mul_one] using! (((dg x).div (df x) (hp x)).add
      ((hasDerivAt_id' x).const_mul C)).sub_const (g 0 / f 0)
  have hc : ConvexOn ℝ univ F :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun x _ => (dF x).continuousAt.continuousWithinAt)
      (fun x _ => (dF x).hasDerivWithinAt)
      (fun x _ => (dD x).hasDerivWithinAt)
      (fun x _ => log_curvature_lower hb (hf x) (hg x) (hh x))
  have hz : derivWithin F (Ioi 0) 0 = 0 := by
    rw [(dF 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    simp [D]
  have hmin : F 0 ≤ F u := hc.isMinOn_of_rightDeriv_eq_zero (by simp) hz (mem_univ u)
  dsimp [F, C] at hmin
  linarith only [hmin]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
