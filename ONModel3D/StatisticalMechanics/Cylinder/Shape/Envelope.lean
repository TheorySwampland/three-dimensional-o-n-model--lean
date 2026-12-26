module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Square
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Shift
import Mathlib.Tactic

/-! The upper endpoint has a common exponentially decreasing envelope for both the value and its first derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

def fade (t : ℝ) := Real.exp (-(1/2) * √t)

def envelope (k : Mode) := Real.exp (-(π * Energy.length k))

theorem summable_envelope : Summable envelope := Energy.summable_modes Real.pi_pos

theorem exp_square (hr : 0 < r) (ht : 0 ≤ t) (k : Mode) :
    Real.exp (-(r:ℝ) * √(square k t)) ≤ fade t * envelope k := by
  have hm : √t ≤ √(square k t) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hk := square_omega ht k
  have hr' := le_mul_of_one_le_left (Real.sqrt_nonneg (square k t))
    (show (1:ℝ) ≤ r by exact_mod_cast hr)
  rw [fade, envelope, ← Real.exp_add, Real.exp_le_exp]
  unfold omega at hk
  linarith only [hm,hk,hr']

theorem shifted_decay (hr : 0 < r) (ht : 0 ≤ t) (k : Mode) :
    ‖shifted r t k‖ ≤ 2 * fade t * envelope k := by
  rw [mul_assoc]
  exact (log_decay (show 1 ≤ (r:ℝ) by exact_mod_cast hr) (square_ge ht k)).trans
    (mul_le_mul_of_nonneg_left (exp_square hr ht k) zero_le_two)

theorem response_decay (hr : 0 < r) (ht : 0 ≤ t) (k : Mode) :
    response r (square k t) ≤ 2 * r * fade t * envelope k := by
  rw [mul_assoc (2*(r:ℝ))]
  exact (response_exp (show 1 ≤ (r:ℝ) by exact_mod_cast hr) (square_ge ht k)).trans
    (mul_le_mul_of_nonneg_left (exp_square hr ht k) (by positivity))

theorem response_bound (hr : 0 < r) (ht : 0 ≤ t) (k : Mode) :
    ‖response r (square k t)‖ ≤ 2 * r * envelope k := by
  have h := response_nonneg (Nat.cast_pos.mpr hr) (square_pos ht k)
  have hf : fade t ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact (response_decay hr ht k).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hf) (Real.exp_pos _).le)

theorem summable_response (hr : 0 < r) (ht : 0 ≤ t) :
    Summable (fun k : Mode => response r (square k t)) :=
  Summable.of_norm_bounded (summable_envelope.mul_left (2*(r:ℝ))) (response_bound hr ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
