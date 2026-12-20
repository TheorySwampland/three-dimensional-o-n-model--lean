module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Concavity in the squared field, continuity/sphere.md, lines 27–32.
The differential inequality makes the ratio of the first derivative
to the field nonincreasing on the positive half-line. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Set

variable {φ φ' φ'' : ℝ → ℝ}

theorem concaveOn_sqrt_of_hasDerivAt (h₁ : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (h₂ : ∀ x, 0 < x → HasDerivAt φ' (φ'' x) x)
    (hle : ∀ x, 0 < x → x * φ'' x ≤ φ' x) :
    ConcaveOn ℝ (Ioi 0) (fun t => φ (Real.sqrt t)) := by
  have hq (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => φ' y / y) ((φ'' x * x - φ' x) / x ^ 2) x := by
    simpa only [mul_one] using (h₂ x hx).fun_div (hasDerivAt_id' x) hx.ne'
  have hanti : AntitoneOn (fun x => φ' x / x) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hq x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hq x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(hq x hx').deriv, mul_comm (φ'' x)]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle x hx')) (sq_nonneg x)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => φ (Real.sqrt t)) (φ' (Real.sqrt t) / Real.sqrt t / 2) t := by
    refine ((h₁ _ (Real.sqrt_pos.mpr ht)).comp t (Real.hasDerivAt_sqrt ht.ne')).congr_deriv ?_
    rw [mul_one_div, div_div, mul_comm (2 : ℝ)]
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  have hx' : 0 < x := interior_subset hx
  have hy' : 0 < y := interior_subset hy
  rw [(hd x hx').deriv, (hd y hy').deriv]
  exact div_le_div_of_nonneg_right
    (hanti (Real.sqrt_pos.mpr hx') (Real.sqrt_pos.mpr hy') (Real.sqrt_le_sqrt hxy)) zero_le_two

theorem concaveOn_sqrt_of_deriv (h₁ : ∀ x, 0 < x → DifferentiableAt ℝ φ x)
    (h₂ : ∀ x, 0 < x → DifferentiableAt ℝ (deriv φ) x)
    (hle : ∀ x, 0 < x → x * deriv (deriv φ) x ≤ deriv φ x) :
    ConcaveOn ℝ (Ioi 0) (fun t => φ (Real.sqrt t)) :=
  concaveOn_sqrt_of_hasDerivAt (fun x hx => (h₁ x hx).hasDerivAt)
    (fun x hx => (h₂ x hx).hasDerivAt) hle

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
