module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Row
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Differentiation of the time resolvent isolates precisely the term proportional to the aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

theorem pole_deriv (s : ℝ) (hu : 0 < u) (j : ℤ) :
    HasDerivAt (fun x => pole s x j) (-(pole s u j ^ 2)) u := by
  have h := ((hasDerivAt_id' u).const_add ((2 * π * j / s)^2)).inv (by positivity)
  simp only [pole, one_div, inv_pow]
  exact h.congr_deriv (by simp only [neg_div, one_div])

theorem row_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (fun x => ∑' j, pole s x j) (-(row s u)) u := by
  have ha : u ∈ Set.Ioi (u/2) := half_lt_self hu
  rw [row, ← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun j x => pole s x j) (g' := fun j x => -(pole s x j ^ 2))
    ((matsubara_real hs (half_pos hu)).summable.mul_right (1 / (u/2)))
    isOpen_Ioi isPreconnected_Ioi (fun j _ hx => pole_deriv s ((half_pos hu).trans hx) j)
    ?_ ha (matsubara_real hs hu).summable ha
  intro j x hx
  rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pole_sq_le s (half_pos hu) (le_of_lt hx) j

theorem linear_deriv (s : ℝ) (hu : 0 < u) :
    HasDerivAt (fun x => s / (2 * √x)) (-(s * linear u)) u := by
  have h := ((hasDerivAt_const u s).div (((hasDerivAt_id' u).sqrt hu.ne').const_mul 2)
    (by positivity))
  exact h.congr_deriv (by unfold linear; field_simp; ring)

theorem response_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (response s) (s * linear u - row s u) u := by
  have h := (row_deriv hs hu).sub (linear_deriv s hu)
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hu] with x hx
  simp only [Pi.sub_apply, (matsubara_real hs hx).tsum_eq, add_sub_cancel_left]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
