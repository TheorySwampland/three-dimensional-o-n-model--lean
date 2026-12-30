module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell.Basis

/-! The exterior bits of one angular cylinder are a measurable
function of the rim. The remaining bits give the interior flag. -/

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

structure Partition (S : Mask h) (d s : Finset Bit) : Prop where
  within : Within h s
  core : Core.Supported S d
  subset : d ⊆ s
  rest_rim : ∀ j : s, j.val ∉ d → S (address within j)

namespace Partition

variable (b : Partition S d s)

def key (z : Outer S) : Row (s \ d) := fun j =>
  let k : s := ⟨_,(Finset.mem_sdiff.mp j.property).1⟩
  Equator.Plane.digit j.val.2 (z ⟨address b.within k,b.rest_rim k (Finset.mem_sdiff.mp j.property).2⟩)

theorem measurable_key : Measurable b.key :=
  measurable_pi_iff.mpr fun _ => (Equator.Plane.measurable_digit _).comp (measurable_pi_apply _)

theorem event (x : Row s) (v : Positive.Config (Patch h)) :
    v ∈ cell b.within x ↔ b.key (separate S v).1 = rest d x ∧
      (separate S v).2 ∈ b.core.event (restrictBits b.subset x) := by
  constructor
  · intro hv
    exact ⟨funext fun j => hv ⟨_,(Finset.mem_sdiff.mp j.property).1⟩,
      fun j => hv ⟨_,b.subset j.property⟩⟩
  rintro ⟨he,hc⟩ j
  by_cases hj : j.val ∈ d
  · exact hc ⟨_,hj⟩
  exact congrFun he ⟨_,Finset.mem_sdiff.mpr ⟨j.property,hj⟩⟩

theorem split_row (x : Row s) :
    ∀ᵐ z ∂prior (Rim S), split S (flag b.within x) z =
      if b.key z = rest d x then cube b.core (restrictBits b.subset x) else 0 := by
  have hm : MeasurableSet {z | b.key z = rest d x} := measurableSet_eq_fun b.measurable_key measurable_const
  have hc := split_flag b.within x _ _ hm (core_measurable b.core (restrictBits b.subset x))
    (b.event x)
  filter_upwards [hc] with z hz
  rw [hz]
  simp only [Set.indicator,Set.mem_ofPred_eq]
  rfl

end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell
end
