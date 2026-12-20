module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A quadratic penalty makes a polynomial concave on the spin interval.
The threshold works for every nonnegative multiple of the penalized potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Filter Set

theorem eventually_concaveOn_sub_sq (F : Polynomial ℝ) :
    ∀ᶠ C : ℝ in atTop, ConcaveOn ℝ (Icc (-1) 1) (fun t => F.eval t - C * t^2) := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num :
    (-1 : ℝ) ≤ 1)) F.derivative.derivative.differentiable.continuous.continuousOn
  filter_upwards [eventually_ge_atTop (F.derivative.derivative.eval x / 2)] with C hC
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun t => F.derivative.eval t - C * (2 * t))
    (f'' := fun t => F.derivative.derivative.eval t - C * 2) ?_ ?_ ?_ ?_
  · exact (F.differentiable.continuous.sub
      (continuous_const.mul (continuous_id'.pow 2))).continuousOn
  · intro t _
    have h : HasDerivAt (fun u => u^2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact ((F.hasDerivAt t).sub (h.const_mul C)).hasDerivWithinAt
  · intro t _
    have h : HasDerivAt (fun u => 2 * u) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
    exact ((F.derivative.hasDerivAt t).sub (h.const_mul C)).hasDerivWithinAt
  · intro t ht
    exact sub_nonpos.mpr ((hx (interior_subset ht)).trans ((div_le_iff₀ (by norm_num)).mp hC))

theorem eventually_concaveOn_mul_sub_sq (F : Polynomial ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      ConcaveOn ℝ (Icc (-1) 1) (fun t => ε * (F.eval t - C * t^2)) := by
  filter_upwards [eventually_concaveOn_sub_sq F] with C hC
  exact fun _ hε => hC.smul hε

theorem concaveOn_linear (a : ℝ) :
    ConcaveOn ℝ (Icc (-1) 1) (fun t => a * t) :=
  (LinearMap.mul ℝ ℝ a).concaveOn (convex_Icc _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
