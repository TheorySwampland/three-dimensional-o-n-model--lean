module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Thermal
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Envelope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Differentiating the logarithmic time sum, with its singular constant mode kept separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

theorem log_shift_deriv (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (fun x => Real.log (1 - Real.exp (-s * √x))) (response s u / 2) u := by
  have hd : 0 < 1 - Real.exp (-s * √u) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_neg_of_pos (by positivity)))
  have h := (((((hasDerivAt_id' u).sqrt hu.ne').const_mul (-s)).exp).const_sub 1).log hd.ne'
  exact h.congr_deriv (by simp only [response,div_mul_eq_div_div]; ring)

theorem shifted_deriv (hr : 0 < r) (ht : 0 < t) (k : Mode) :
    HasDerivAt (fun x => shifted r x k) (response r (square k t)/2) t := by
  have h := (log_shift_deriv (Nat.cast_pos.mpr hr) (square_pos ht.le k)).comp t
    ((hasDerivAt_id' t).const_add (omega k ^ 2))
  exact h.congr_deriv (mul_one _)

theorem sum_shifted_deriv (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun x => ∑' k : Mode, shifted r x k)
      ((∑' k : Mode, response r (square k t))/2) t := by
  rw [← tsum_div_const]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k x => shifted r x k) (g' := fun k x => response r (square k x)/2)
    ((summable_envelope.mul_left (2*(r:ℝ))).div_const 2) isOpen_Ioi isPreconnected_Ioi
    (fun k _ hx => shifted_deriv hr hx k) ?_ ht (summable_shifted hr ht.le) ht
  intro k x hx
  rw [norm_div, Real.norm_of_nonneg zero_le_two]
  exact div_le_div_of_nonneg_right (response_bound hr (le_of_lt hx) k) zero_le_two

theorem thermal_deriv (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (thermal r) (slope r t) t := by
  have h := ((log_shift_deriv (Nat.cast_pos.mpr hr) ht).const_mul (-2)).fun_sub
    ((sum_shifted_deriv hr ht).const_mul 2)
  exact h.congr_deriv (by unfold slope; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
