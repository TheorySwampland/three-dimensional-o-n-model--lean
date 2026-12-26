module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The elementary edge bound is available at every separation. A
strict improvement will only be needed on part of the returning shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision QFTInfra.Foundation
open Return (Tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
    {Γ : Ring.Gauge} {y v : Point 2}

theorem abs_leg_le_at (h : SampleAt ν S z μ Γ U) (hy : y ≠ 0) (hv : v ≠ 0) :
    |legAt U ν z Γ y v| ≤ 2 * Γ.kernel 0 y := by
  have hd : ([0,0] : List (Point 2)).Disjoint [v,y] := by simp [List.Disjoint,hv.symm,hy.symm]
  have he := joint_edge_sep U h.toSeparatedBound hd
  have hp := Ring.Control.kernel_pos Γ hv.symm
  rw [legAt, abs_div, abs_of_nonneg (joint_nonneg_sep U h.toSeparatedBound hd),
    abs_of_pos hp, div_le_iff₀ hp]
  simp [h.joint_pair hy.symm, h.joint_pair hv.symm] at he
  linarith only [(abs_le.mp he).2]

theorem leg_bound_at (h : SampleAt ν S z μ Γ U) (hy : UnitAt Γ y) (hv : v ≠ 0) :
    0 ≤ legAt U ν z Γ y v ∧ legAt U ν z Γ y v ≤ 2 := by
  have he := abs_leg_le_at h hy.ne_zero hv
  rw [hy.kernel, mul_one] at he
  refine ⟨div_nonneg (joint_nonneg_sep U h.toSeparatedBound ?_) (Ring.Control.kernel_pos Γ hv.symm).le,
    (abs_le.mp he).2⟩
  simp [List.Disjoint, hv.symm, hy.ne_zero.symm]

theorem abs_leg_le (h : Sample ν S z μ Δ U) (hy : y ≠ 0) (hv : v ≠ 0) :
    |leg U ν z Δ y v| ≤ 2 * powerKernel Δ 0 y :=
  abs_leg_le_at h.general hy hv

theorem leg_bound (h : Sample ν S z μ Δ U) (hy : Pole.Unit Δ y) (hv : v ≠ 0) :
    0 ≤ leg U ν z Δ y v ∧ leg U ν z Δ y v ≤ 2 :=
  leg_bound_at h.general (general_unit hy) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
