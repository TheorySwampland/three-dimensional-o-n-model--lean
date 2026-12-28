module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real diamond flow in the two radial null coordinates
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


variable {x : Point 2} {u : ℝ} (s : ℝ)

theorem param_lt : |flowParameter s| < 1 := by
  rw [flowParameter, abs_neg]
  exact Real.abs_tanh_lt_one _

theorem param_pos : 0 < 1 - flowParameter s ^ 2 := by
  rw [flowParameter, neg_sq]
  exact sub_pos.mpr (Real.tanh_sq_lt_one (s/2))

theorem param_neg : flowParameter (-s) = -flowParameter s := by
  rw [flowParameter, flowParameter, neg_div, Real.tanh_neg]

theorem axis_pos (hu : |u| < 1) : 0 < 1 + flowParameter s * u := by
  have h := (mul_le_of_le_one_right (abs_nonneg (flowParameter s)) hu.le).trans_lt (param_lt s)
  rw [← abs_mul] at h
  linarith only [(abs_lt.mp h).1]

theorem denominator (x : Point 2) :
    flowDenom s x = (1 + flowParameter s * left x) * (1 + flowParameter s * right x) := by
  rw [flowDenom, interval_factor, left, right]
  ring

theorem denom_pos (hx : x ∈ region) : 0 < flowDenom s x := by
  rw [denominator]
  exact mul_pos (axis_pos s (left_small hx)) (axis_pos s (right_small hx))

theorem factor_pos (hx : x ∈ region) : 0 < flowFactor s x :=
  div_pos (param_pos s) (denom_pos s hx)

theorem space_coordinates (x : Point 2) (i : Fin 2) :
    flowPoint s x i.succ = flowFactor s x * x i.succ := by
  fin_cases i <;> simp [flowPoint, time]

theorem plane_flow (x : Point 2) : plane (flowPoint s x) = flowFactor s x • plane x := by
  ext i
  exact space_coordinates s x i

theorem time_coordinate (x : Point 2) :
    flowPoint s x 0 = flowFactor s x * x 0 + flowOffset s x := by simp [flowPoint]

def step (s u : ℝ) := (u + flowParameter s) / (1 + flowParameter s * u)

theorem step_lt (hu : |u| < 1) : |step s u| < 1 := by
  have hp := axis_pos s hu
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hu
  obtain ⟨h₃, h₄⟩ := abs_lt.mp (param_lt s)
  rw [step, abs_lt, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · linarith only [mul_pos (show 0 < 1+u by linarith) (show 0 < 1+flowParameter s by linarith)]
  · linarith only [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₄)]

private theorem move {v : ℝ} (hu : |u| < 1) (hv : |v| < 1)
    (h₁ : minkowski x x = u * v) (h₂ : 2 * x 0 = u + v) :
    flowFactor s x * u + flowOffset s x = step s u := by
  have hd : flowDenom s x = (1 + flowParameter s * u) * (1 + flowParameter s * v) := by
    rw [flowDenom, h₁, mul_right_comm 2, h₂]
    ring
  have hp := axis_pos s hu
  have hp' := axis_pos s hv
  rw [flowFactor, flowOffset, step, hd, h₁, mul_right_comm 2 _ (x 0), h₂]
  field_simp
  ring

theorem left_move (hx : x ∈ region) : left (flowPoint s x) = step s (left x) := by
  rw [left, time_coordinate, plane_flow, norm_smul, Real.norm_eq_abs, abs_of_pos (factor_pos s hx),
    ← move s (left_small hx) (right_small hx) (interval_factor x) (by unfold left right; ring), left]
  ring

theorem right_move (hx : x ∈ region) : right (flowPoint s x) = step s (right x) := by
  rw [right, time_coordinate, plane_flow, norm_smul, Real.norm_eq_abs, abs_of_pos (factor_pos s hx),
    ← move s (right_small hx) (left_small hx) ((interval_factor x).trans (mul_comm _ _))
      (by unfold left right; ring), right]
  ring

theorem moves (hx : x ∈ region) : flowPoint s x ∈ region := by
  rw [region_iff, left_move s hx, right_move s hx]
  exact ⟨(abs_lt.mp (step_lt s (left_small hx))).1, (abs_lt.mp (step_lt s (right_small hx))).2⟩

theorem step_inverse (hu : |u| < 1) : step (-s) (step s u) = u := by
  have hp := axis_pos s hu
  have hq := axis_pos (-s) (step_lt s hu)
  rw [step, param_neg] at hq
  rw [step, step, param_neg, div_eq_iff hq.ne']
  linear_combination div_mul_cancel₀ (u + flowParameter s) hp.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
