module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Align the nonzero part of a direction with the microscopic ball in the new chart. Only separation from the far mark is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

def Away (z : Point 2) (ε : ℝ) (D : Point 2 → ℝ) : Prop :=
  ∀ q, D q ≠ 0 → ε ≤ chord z q

variable {f : Point 2 → ℝ}

theorem FrameAt.support (h : FrameAt r ε δ p z) (hf : Away z ε f)
    (x : Point 2) (hx : reflect p f x ≠ 0) : ‖x‖ ≤ extent (ε/2) := by
  have hn : x ≠ p := fun he => hx (by rw [reflect,ite_eq_left he])
  rw [reflect,ite_eq_right hn] at hx
  have he := lower h.positive (hf _ hx) h.between.2
  have ht := turn_bound (half_pos h.positive) he
  rwa [turn_twice] at ht

theorem FrameAt.local_support (h : FrameAt r ε δ p z) (hf : Away z ε f)
    (x : Point 2) (hx : transfer (turn p 0) (limit r ε) (reflect p f) x ≠ 0) : ‖x‖ ≤ r := by
  let a := limit r ε
  have ha := limit_pos h.radius h.positive
  let q := a⁻¹ • (a • turn p 0 + x)
  have hh : x = a • (q - turn p 0) := by
    rw [smul_sub,show a • q = a • turn p 0 + x from smul_inv_smul₀ ha.ne' _,add_sub_cancel_left]
  have hu := h.support hf q hx
  rw [hh,norm_smul,Real.norm_of_nonneg ha.le]
  have hv : ‖q - turn p 0‖ ≤ 2*extent (ε/2) :=
    (norm_sub_le ..).trans ((add_le_add hu h.origin).trans_eq (two_mul _).symm)
  have he := extent_pos (half_pos h.positive)
  exact (mul_le_mul_of_nonneg_left hv ha.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem FrameAt.zero (h : FrameAt r ε δ p z) (hf : f 0 = 0) :
    transfer (turn p 0) (limit r ε) (reflect p f) 0 = 0 := by
  have ha := limit_pos h.radius h.positive
  rw [transfer,add_zero,inv_smul_smul₀ ha.ne',reflect_turn h.pole_ne.symm,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
