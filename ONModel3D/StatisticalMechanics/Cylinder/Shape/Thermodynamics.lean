module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.ThermalDerivative
import Mathlib.Tactic

/-! The second derivative of the aspect contrast contains only the difference of the discrete longitudinal sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

theorem square_response_deriv (hr : 0 < r) (ht : 0 < t) (k : Mode) :
    HasDerivAt (fun x => response r (square k x))
      (r * linear (square k t) - row r (square k t)) t := by
  have h := (response_deriv (Nat.cast_pos.mpr hr) (square_pos ht.le k)).comp t
    ((hasDerivAt_id' t).const_add (omega k ^ 2))
  exact h.congr_deriv (mul_one _)

theorem square_response_bound (hr : 0 < r) (ht : 0 ≤ t) (k : Mode) :
    ‖r * linear (square k t) - row r (square k t)‖ ≤
      4 * r * (1 / (Energy.length k)^3) := by
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (linear_nonneg _)),
    Real.norm_of_nonneg (row_nonneg _ _)]
  linarith only [row_bound hr ht k, mul_le_mul_of_nonneg_left
    (linear_bound ht k) (Nat.cast_nonneg r)]

theorem sum_response_deriv (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun x => ∑' k : Mode, response r (square k x))
      (∑' k : Mode, (r * linear (square k t) - row r (square k t))) t :=
  hasDerivAt_tsum_of_isPreconnected (g := fun k x => response r (square k x))
    (g' := fun k x => r * linear (square k x) - row r (square k x))
    (summable_cube.mul_left (4*(r:ℝ))) isOpen_Ioi isPreconnected_Ioi
    (fun k _ hx => square_response_deriv hr hx k)
    (fun k _ hx => square_response_bound hr (le_of_lt hx) k)
    ht (summable_response hr ht.le) ht

theorem slope_deriv (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (slope r) (curvature r t - r * offset t) t := by
  have h := ((response_deriv (Nat.cast_pos.mpr hr) ht).fun_add (sum_response_deriv hr ht)).neg
  refine h.congr_deriv ?_
  rw [((summable_linear ht.le).mul_left (r:ℝ)).tsum_sub (summable_curvature hr ht.le),
    tsum_mul_left, curvature, offset]
  ring

theorem contrast_deriv (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun x => slope r x - r * slope 1 x) (curvature r t - r * curvature 1 t) t := by
  have h := (slope_deriv hr ht).fun_sub ((slope_deriv Nat.one_pos ht).const_mul (r:ℝ))
  exact h.congr_deriv (by rw [Nat.cast_one]; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
