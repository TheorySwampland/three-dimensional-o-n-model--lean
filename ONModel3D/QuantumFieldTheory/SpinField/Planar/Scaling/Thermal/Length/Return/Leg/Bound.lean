module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The common envelope gives a uniform bound for the one-leg ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision QFTInfra.Foundation
open FirstZero.Return (Tail)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
