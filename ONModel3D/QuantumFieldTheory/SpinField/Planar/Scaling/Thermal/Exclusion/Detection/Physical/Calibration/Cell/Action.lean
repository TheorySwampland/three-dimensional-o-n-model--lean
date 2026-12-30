module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell.Wave

/-! On vectors constant on the recorded angular cells the Haar
projection reproduces the full digit reset, including the rim key. -/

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

include hν hh in
theorem rank_entry (u : Row s → ℝ) (a : Row (s \ d)) (x : Row s) :
    (rankOne ℝ (b.vector u a) (b.vector u a))
      (if a = rest d x then b.basis x else 0) =
    ∑ y : Row s, (entries s d u y x).re • (if a = rest d y then b.basis y else 0) := by
  by_cases he : a = rest d x
  · rw [ite_eq_left he,rankOne_apply]
    conv_lhs =>
      rhs
      unfold vector
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [entries_apply]
    by_cases hy : a = rest d y
    · rw [ite_eq_left hy.symm,ite_eq_left (hy.symm.trans he),ite_eq_left hy,smul_smul,
        b.scaled_entry hν hh u he.symm,Complex.ofReal_re]
    rw [ite_eq_right (Ne.symm hy),ite_eq_right hy,smul_zero,smul_zero]
  rw [ite_eq_right he,map_zero]
  symm
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : a = rest d y
  · rw [entries_apply,ite_eq_right (show rest d y ≠ rest d x from fun h => he (hy.trans h)),
      Complex.zero_re,zero_smul]
  rw [ite_eq_right hy,smul_zero]

theorem inside_flag (x : Row s) :
    inside (b.column hν hh hn).project (flag b.within x) =
      ∑ y : Row s, (entries s d u y x).re • flag b.within y := by
  let G := (b.column hν hh hn).project
  let f (y : Row s) := (entries s d u y x).re • flag b.within y
  have hf (y : Row s) : ∀ᵐ z ∂prior (Rim S), split S (f y) z =
      (entries s d u y x).re • (if b.key z = rest d y then b.basis y else 0) := by
    unfold f
    rw [map_smul]
    filter_upwards [b.split_row y,Lp.coeFn_smul (entries s d u y x).re
      (split S (flag b.within y))] with z hz hv
    rw [hv,Pi.smul_apply,hz]
    rfl
  apply (split S).injective
  change split S (inside G (flag b.within x)) = split S (∑ y, f y)
  rw [split_inside,map_sum]
  apply Lp.ext
  filter_upwards [G.operator_ae (split S (flag b.within x)),b.split_row x,
    ae_all_iff.mpr hf,Lp.coeFn_fun_finsetSum Finset.univ (fun y => split S (f y))] with z hz hx he hv
  rw [hz,hx,hv]
  simp only [he]
  exact b.rank_entry hν hh _ _ _

theorem actual_flag (U : Exterior h) (x : Row s) :
    actual hh (b.column hν hh hn).project (attach U (flag b.within x)) =
      realPlane hν (Equator.Loop.Time.Light.Edge.digit hν s (entries s d u))
        (attach U (flag b.within x)) := by
  rw [actual, Positive.Disk.intertwines hh U, b.inside_flag hν hh hn,
    matrix_flag hν hh b.within]

theorem actual_smaller (U : Exterior h) {t : Finset Bit} (ht : Within h t)
    (hst : t ⊆ s) (x : Row t) :
    actual hh (b.column hν hh hn).project (attach U (flag ht x)) =
      realPlane hν (Equator.Loop.Time.Light.Edge.digit hν s (entries s d u))
        (attach U (flag ht x)) := by
  rw [refine_flag ht b.within hst,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split
  · exact b.actual_flag hν hh hn _ _
  simp

end Partition
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell
end
