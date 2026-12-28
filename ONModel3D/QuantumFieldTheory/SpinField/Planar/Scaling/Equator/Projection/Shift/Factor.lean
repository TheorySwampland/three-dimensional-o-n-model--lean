module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transformation of the distances to the tips
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


variable {x : Point 2} (s : ℝ)

private theorem exp_param :
    (1 - flowParameter s) * Real.exp (-s) = 1 + flowParameter s := by
  have hp := Real.cosh_pos (s/2)
  have he : Real.exp (s/2) * Real.exp (-s) = Real.exp (-(s/2)) := by
    rw [← Real.exp_add, show s/2 + -s = -(s/2) by ring]
  rw [← Real.cosh_add_sinh, ← Real.cosh_sub_sinh (s/2)] at he
  rw [flowParameter, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith only [he]

private theorem exp_plus :
    (1 - flowParameter s ^ 2) * Real.exp (-s) = (1 + flowParameter s)^2 := by
  rw [show 1 - flowParameter s ^ 2 = (1 + flowParameter s) * (1 - flowParameter s) by ring,
    mul_assoc, exp_param, sq]

private theorem exp_minus :
    (1 - flowParameter s ^ 2) * Real.exp s = (1 - flowParameter s)^2 := by
  simpa only [param_neg, neg_sq, neg_neg, sub_eq_add_neg] using exp_plus (-s)

theorem plus_move (hx : x ∈ region) :
    plus (flowPoint s x) = flowFactor s x * Real.exp (-s) * plus x := by
  have hu := axis_pos s (left_small hx)
  have hv := axis_pos s (right_small hx)
  rw [plus_eq, plus_eq, left_move s hx, right_move s hx, step, step, flowFactor,
    div_mul_eq_mul_div, exp_plus, denominator]
  generalize hl : 1 + flowParameter s * left x = b at hu ⊢
  generalize hr : 1 + flowParameter s * right x = c at hv ⊢
  field_simp
  rw [← hl, ← hr]
  ring

theorem minus_move (hx : x ∈ region) :
    minus (flowPoint s x) = flowFactor s x * Real.exp s * minus x := by
  have hu := axis_pos s (left_small hx)
  have hv := axis_pos s (right_small hx)
  rw [minus_eq, minus_eq, left_move s hx, right_move s hx, step, step, flowFactor,
    div_mul_eq_mul_div, exp_minus, denominator]
  generalize hl : 1 + flowParameter s * left x = b at hu ⊢
  generalize hr : 1 + flowParameter s * right x = c at hv ⊢
  field_simp
  rw [← hl, ← hr]
  ring

theorem center_move (hx : x ∈ region) :
    center (flowPoint s x) = flowFactor s x * center x := by
  have hu := axis_pos s (left_small hx)
  have hv := axis_pos s (right_small hx)
  rw [center, center, interval_factor, interval_factor, left_move s hx, right_move s hx, step, step,
    flowFactor, denominator]
  generalize hl : 1 + flowParameter s * left x = b at hu ⊢
  generalize hr : 1 + flowParameter s * right x = c at hv ⊢
  field_simp
  rw [← hl, ← hr]
  ring

theorem factor_inverse (hx : x ∈ region) :
    flowFactor (-s) (flowPoint s x) * flowFactor s x = 1 := by
  have hp := (show 0 < center x by linarith [center_large hx, norm_nonneg (plane x)])
  apply mul_right_cancel₀ hp.ne'
  rw [one_mul, mul_assoc, ← center_move s hx, ← center_move (-s) (moves s hx),
    center, interval_factor, left_move _ (moves s hx), right_move _ (moves s hx),
    left_move s hx, right_move s hx, step_inverse s (left_small hx),
    step_inverse s (right_small hx), ← interval_factor]
  rfl

theorem inverse (hx : x ∈ region) : flowPoint (-s) (flowPoint s x) = x := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have hl : left (flowPoint (-s) (flowPoint s x)) = left x := by
      rw [left_move _ (moves s hx), left_move s hx, step_inverse s (left_small hx)]
    have hr : right (flowPoint (-s) (flowPoint s x)) = right x := by
      rw [right_move _ (moves s hx), right_move s hx, step_inverse s (right_small hx)]
    unfold left at hl
    unfold right at hr
    linarith only [hl, hr]
  | succ i =>
    rw [space_coordinates, space_coordinates, ← mul_assoc, factor_inverse s hx, one_mul]

theorem image : flowPoint s '' region = region := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hx => moves s hx) ?_
  intro x hx
  exact ⟨_, moves (-s) hx, by simpa only [neg_neg] using inverse (-s) hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
