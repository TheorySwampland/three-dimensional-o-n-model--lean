module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slot
import Mathlib.Tactic.Ring

/-! A normalized conditional wave on the finite digit rows lifts
to a unit Haar column with exactly the same exterior controls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Disk (Exterior anchor extension attach attach_inner coupling)
open Positive.Disk.Split (Mask Rim Core Outer Space Ensemble combine Operator actual inside)
open Positive.Rank (Patch)
open Positive.Cross.Plane (State)
open FixedCenter.Large.Projection (lift inner_lift)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Classical InnerProductSpace Topology

variable {h : ℕ} {S : Mask h}


open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row in_area)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate)
open Positive.Disk.Split (separate)
open Angle (Within exchange address cell slide)

variable {s : Finset Bit} {x y : Row s}


open Angle (flag flag_ae flat flat_ae sum_flag)
open Positive.Disk.Split (split split_lift_ae slice)
open Equator.Loop.Time.Light.Wave (rest restrictBits)
open Planar.Recovery.Plane.Hole.Assembly (divide divide_apply divide_hole divide_rest)

variable {d : Finset Bit}

open Planar.Recovery.Plane.Hole.Project (Normalized entries entries_apply)
open Positive.Disk.Split (Column split_inside)
open InnerProductSpace (rankOne rankOne_apply)

namespace Partition

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h) (b : Partition S d s) {u : Row s → ℝ}
    (hn : Normalized s d u)

def basis (x : Row s) : Space S := cube b.core (restrictBits b.subset x)

def vector (u : Row s → ℝ) (a : Row (s \ d)) : Space S :=
  ∑ x : Row s, if rest d x = a then
    (Real.sqrt (Fintype.card (Row d)) * u x) • b.basis x else 0

theorem basis_off {x y : Row s} (hr : rest d x = rest d y) (he : x ≠ y) :
    ⟪b.basis x,b.basis y⟫_ℝ = 0 := by
  rw [basis,basis,cube_inner]
  refine flag_off _ fun hc => he ((divide b.subset).injective ?_)
  rw [divide_apply,divide_apply,hr,hc]

theorem vector_entry (u : Row s → ℝ) {a : Row (s \ d)} {x : Row s} (hx : rest d x = a) :
    ⟪b.vector u a,b.basis x⟫_ℝ =
      (Real.sqrt (Fintype.card (Row d)) * u x) * ⟪b.basis x,b.basis x⟫_ℝ := by
  rw [vector,sum_inner,Finset.sum_eq_single x]
  · rw [ite_eq_left hx,real_inner_smul_left]
  · intro y _ hy
    by_cases hh' : rest d y = a
    · rw [ite_eq_left hh',real_inner_smul_left,b.basis_off (hh'.trans hx.symm) hy,mul_zero]
    rw [ite_eq_right hh',inner_zero_left]
  simp

include hν hh in
theorem scaled_entry (u : Row s → ℝ) {a : Row (s \ d)} {x : Row s} (hx : rest d x = a)
    (c : ℝ) : ⟪b.vector u a,b.basis x⟫_ℝ * (Real.sqrt (Fintype.card (Row d)) * c) = c * u x := by
  rw [b.vector_entry u hx]
  have he : (Fintype.card (Row d) : ℝ) * ⟪b.basis x,b.basis x⟫_ℝ = 1 := by
    rw [basis,cube_inner]
    exact flag_weight hν hh _ _
  calc
    _ = (Real.sqrt (Fintype.card (Row d)))^2 * ⟪b.basis x,b.basis x⟫_ℝ * (c*u x) := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _),he,one_mul]

include hν hh hn in
theorem vector_unit (a : Row (s \ d)) : ‖b.vector u a‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow,← real_inner_self_eq_norm_sq]
  refine Eq.trans ?_ (hn a)
  conv_lhs =>
    rhs
    unfold vector
  rw [inner_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases he : rest d y = a
  · rw [ite_eq_left he,ite_eq_left he,real_inner_smul_right,mul_comm,
      b.scaled_entry hν hh u he,sq]
  rw [ite_eq_right he,ite_eq_right he,inner_zero_right]

def column : Column S where
  wave z := b.vector u (b.key z)
  measurable := ((show StronglyMeasurable (b.vector u) from .of_discrete).comp_measurable
    b.measurable_key).aestronglyMeasurable
  unit z := b.vector_unit hν hh hn (b.key z)

theorem column_nonneg (hp : ∀ x, 0 ≤ u x) : (b.column hν hh hn).Nonneg := by
  refine .of_forall fun z => ?_
  let f (x : Row s) := if rest d x = b.key z then
    (Real.sqrt (Fintype.card (Row d)) * u x) • b.basis x else 0
  have he (x : Row s) : ∀ᵐ v ∂prior (Core S), 0 ≤ f x v := by
    unfold f
    split
    · filter_upwards [cube_nonneg b.core (restrictBits b.subset x),
        Lp.coeFn_smul (Real.sqrt (Fintype.card (Row d)) * u x) (b.basis x)] with v hv hv'
      rw [hv',Pi.smul_apply,smul_eq_mul]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hp _)) hv
    filter_upwards [Lp.coeFn_zero ℝ 2 (prior (Core S))] with v hv
    exact (le_of_eq hv.symm)
  filter_upwards [ae_all_iff.mpr he,Lp.coeFn_fun_finsetSum Finset.univ f] with v hv hv'
  change 0 ≤ (∑ x, f x) v
  rw [hv']
  exact Finset.sum_nonneg fun x _ => hv x

end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell
end
