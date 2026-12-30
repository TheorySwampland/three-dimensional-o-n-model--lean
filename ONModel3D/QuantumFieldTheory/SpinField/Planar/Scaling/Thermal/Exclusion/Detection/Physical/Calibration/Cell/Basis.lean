module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell.Branch
import Mathlib.Tactic.Positivity

/-! The Haar weights of the angular cylinders are equal by the
matrix unit action. After splitting, the same identity normalizes
the core flags for any choice of rim. -/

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

theorem flag_off (hs : Within h s) {x y : Row s} (he : x ≠ y) :
    ⟪flag hs x,flag hs y⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [flag_ae hs x,flag_ae hs y] with u hx hy
  rw [hx,hy]
  by_cases hu : u ∈ cell hs x
  · have hv : u ∉ cell hs y := fun hv => he (funext fun i => (hu i).symm.trans (hv i))
    rw [Set.indicator_of_notMem hv,inner_zero_right]
    rfl
  rw [Set.indicator_of_notMem hu,inner_zero_left]
  rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h)

include hν hh in
theorem flag_weight (hs : Within h s) (x : Row s) :
    (Fintype.card (Row s) : ℝ) * ⟪flag hs x,flag hs x⟫_ℝ = 1 := by
  have hd := Angle.flat_inner h
  have hc (y : Row s) : ⟪flag hs y,flat h⟫_ℝ = ⟪flag hs x,flag hs x⟫_ℝ := by
    have he : ⟪flag hs y,flat h⟫_ℝ = ⟪flag hs x,flat h⟫_ℝ := by
      rw [← Angle.entry_flat hν hh hs y x,← adjoint_inner_right,Angle.entry_adjoint,
        Angle.entry_flat hν hh hs,real_inner_comm]
    rw [he,← sum_flag hs,inner_sum,Finset.sum_eq_single x]
    · intro y _ hy
      exact flag_off hs (Ne.symm hy)
    simp
  have ht : ⟪∑ y, flag hs y,flat h⟫_ℝ = 1 := by rw [sum_flag,hd]
  simpa only [sum_inner,hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using ht

variable (hs : Core.Supported S d)

theorem core_measurable (x : Row d) : MeasurableSet (hs.event x) := by
  unfold Core.Supported.event
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((Equator.Plane.measurable_digit _).comp (measurable_pi_apply _)) measurable_const

def cube (x : Row d) : Space S :=
  indicatorConstLp 2 (core_measurable hs x) (measure_ne_top _ _) (1:ℝ)

theorem cube_nonneg (x : Row d) : 0 ≤ᵐ[prior (Core S)] ⇑(cube hs x) := by
  have he : ⇑(cube hs x) =ᵐ[prior (Core S)] (hs.event x).indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn (hs := core_measurable hs x) (hμs := measure_ne_top _ _)
  filter_upwards [he] with u hu
  rw [hu]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem cube_split (x : Row d) :
    ⇑(split S (flag hs.within x)) =ᵐ[prior (Rim S)] fun _ => cube hs x := by
  have he := split_flag hs.within x Set.univ (hs.event x) MeasurableSet.univ (core_measurable hs x)
    (fun v => by simp only [Set.mem_univ,true_and]; exact hs.event_iff x v)
  simpa only [Set.indicator_univ,cube] using he

theorem cube_inner (x y : Row d) :
    ⟪cube hs x,cube hs y⟫_ℝ = ⟪flag hs.within x,flag hs.within y⟫_ℝ := by
  rw [← (split S).inner_map_map]
  symm
  rw [L2.inner_def]
  refine Eq.trans (b := ∫ _z, ⟪cube hs x,cube hs y⟫_ℝ ∂prior (Rim S)) (integral_congr_ae ?_) (by simp)
  filter_upwards [cube_split hs x,cube_split hs y] with z hx hy
  rw [hx,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell
end
