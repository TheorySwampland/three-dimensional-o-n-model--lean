module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The elementary edge bound is available at every separation. A
strict improvement will only be needed on part of the returning shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision QFTInfra.Foundation
open Return (Tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
    {y v : Point 2}

theorem abs_leg_le (h : Sample ν S z μ Δ U) (hy : y ≠ 0) (hv : v ≠ 0) :
    |leg U ν z Δ y v| ≤ 2 * powerKernel Δ 0 y := by
  have hd : ([0,0] : List (Point 2)).Disjoint [v,y] := by simp [List.Disjoint,hv.symm,hy.symm]
  have he := joint_edge_power h hd
  have hp := powerKernel_pos Δ hv.symm
  rw [leg, abs_div, abs_of_nonneg (joint_nonneg U h.toRegular h.grid hd),
    abs_of_pos hp, div_le_iff₀ hp]
  simp [joint_pair h hy.symm] at he
  linarith only [(abs_le.mp he).2]

theorem leg_bound (h : Sample ν S z μ Δ U) (hy : Pole.Unit Δ y) (hv : v ≠ 0) :
    0 ≤ leg U ν z Δ y v ∧ leg U ν z Δ y v ≤ 2 := by
  have he := abs_leg_le h hy.ne_zero hv
  rw [hy.kernel, mul_one] at he
  refine ⟨div_nonneg (joint_nonneg U h.toRegular h.grid ?_) (powerKernel_pos Δ hv.symm).le,
    (abs_le.mp he).2⟩
  simp [List.Disjoint, hv.symm, hy.ne_zero.symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
