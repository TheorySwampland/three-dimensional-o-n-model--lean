module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Decay
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Surface
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Uniform summable bounds for the nonzero transverse frequencies, at any nonnegative scaled mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

def square (k : Mode) (t : ℝ) := omega k ^ 2 + t

def slope (r : ℕ) (t : ℝ) :=
  -(response r t + ∑' k : Mode, response r (square k t))

def curvature (r : ℕ) (t : ℝ) :=
  row r t + ∑' k : Mode, row r (square k t)

def offset (t : ℝ) :=
  linear t + ∑' k : Mode, linear (square k t)

theorem omega_ge (k : Mode) : Energy.length k ≤ omega k :=
  le_mul_of_one_le_left (Energy.length_nonneg k) (by linarith only [Real.pi_gt_three])

theorem square_pos (ht : 0 ≤ t) (k : Mode) : 0 < square k t := by
  have := omega_pos k
  unfold square
  positivity

theorem square_omega (ht : 0 ≤ t) (k : Mode) : omega k ≤ √(square k t) := by
  exact (Real.sqrt_sq (omega_pos k).le).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right ht))

theorem square_ge (ht : 0 ≤ t) (k : Mode) : 1 ≤ √(square k t) :=
  (Energy.length_ge k).trans ((omega_ge k).trans (square_omega ht k))

theorem reciprocal_cube (ht : 0 ≤ t) (k : Mode) :
    1 / (√(square k t))^3 ≤ 1 / (Energy.length k)^3 :=
  one_div_le_one_div_of_le (pow_pos (length_pos k) _)
    (pow_le_pow_left₀ (Energy.length_nonneg k) ((omega_ge k).trans (square_omega ht k)) _)

theorem linear_nonneg (u : ℝ) : 0 ≤ linear u := by unfold linear; positivity

theorem linear_bound (ht : 0 ≤ t) (k : Mode) :
    linear (square k t) ≤ 1 / (Energy.length k)^3 := by
  have h := square_pos ht k
  refine le_trans ?_ (reciprocal_cube ht k)
  exact one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem row_bound (hr : 0 < r) (ht : 0 ≤ t) (k : Mode) :
    row r (square k t) ≤ (3 * (r:ℝ)) * (1 / (Energy.length k)^3) := by
  refine (row_decay (by exact_mod_cast hr : (1:ℝ) ≤ r) (square_ge ht k)).trans ?_
  exact le_trans (by rw [mul_one_div]) (mul_le_mul_of_nonneg_left (reciprocal_cube ht k)
    (by positivity : 0 ≤ 3 * (r:ℝ)))

theorem summable_linear (ht : 0 ≤ t) :
    Summable (fun k : Mode => linear (square k t)) :=
  summable_cube.of_nonneg_of_le (fun _ => linear_nonneg _) (linear_bound ht)

theorem summable_curvature (hr : 0 < r) (ht : 0 ≤ t) :
    Summable (fun k : Mode => row r (square k t)) :=
  (summable_cube.mul_left (3 * (r:ℝ))).of_nonneg_of_le
    (fun _ => row_nonneg _ _) (row_bound hr ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
