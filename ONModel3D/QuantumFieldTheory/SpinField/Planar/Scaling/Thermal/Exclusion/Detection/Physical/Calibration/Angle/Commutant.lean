module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Scalar

/-! An exterior operator commutes with the full square action as
soon as it commutes with each of the complex matrix units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Equator.Loop.Time.Light
open Positive.Rank (Patch)
open Positive.Disk (Exterior extension attach intertwines)
open Positive.Cross.Plane (State)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h)

variable {T : Plane.Whole ν →L[ℂ] Plane.Whole ν}
    (hc : ∀ (s : Finset Bit), Within h s → ∀ x y : Row s, Commute T (piece hν x y))

include hh hc

private theorem test_scalar (U W : Exterior h) :
    ∃ c : ℝ, ∀ v w, ⟪attach W w,realPlane hν T (attach U v)⟫_ℝ = c * ⟪w,v⟫_ℝ := by
  let Y := (adjoint (attach W)).comp ((realPlane hν T).comp (attach U))
  have he (s : Finset Bit) (hs : Within h s) (x y : Row s) (v : Positive.Square.Space h) :
      Y (entry hν hh x y v) = entry hν hh x y (Y v) := by
    refine ext_inner_left ℝ fun w => ?_
    have ha : T (piece hν x y (upright hν (attach U v))) =
        piece hν x y (T (upright hν (attach U v))) :=
      DFunLike.congr_fun (hc _ hs x y).eq _
    rw [← adjoint_inner_left (entry hν hh x y),entry_adjoint]
    simp only [Y,ContinuousLinearMap.comp_apply,adjoint_inner_right,realPlane_inner]
    rw [← entry_attach hν hh hs,← entry_attach hν hh hs,ha,
      ← adjoint_inner_left (piece hν x y),piece_adjoint]
  obtain ⟨c,hm⟩ := scalar_of_entries hν hh he
  refine ⟨c,fun v w => ?_⟩
  rw [← adjoint_inner_right]
  change ⟪w,Y v⟫_ℝ = _
  rw [hm,real_inner_smul_right]

theorem outside_of_commute : Positive.Disk.Split.Outside hh (realPlane hν T) := by
  intro A x
  let B := (extension hh).act A
  let L := realPlane hν T
  have he (U : Exterior h) (v : Positive.Square.Space h) :
      L (B (attach U v)) = B (L (attach U v)) := by
    refine sub_eq_zero.mp (Positive.Disk.total hh _ fun W w => ?_)
    obtain ⟨c,hc'⟩ := test_scalar hν hh hc U W
    rw [real_inner_comm,inner_sub_right,← adjoint_inner_left B]
    unfold B L
    rw [(extension hh).dual,intertwines hh U,intertwines hh W,hc',hc',adjoint_inner_left,sub_self]
  let C := L.comp B - B.comp L
  have hzero (z : State) : adjoint C z = 0 := by
    refine Positive.Disk.total hh _ fun U u => ?_
    rw [adjoint_inner_left]
    change ⟪z,L (B (attach U u)) - B (L (attach U u))⟫_ℝ = 0
    rw [he,sub_self,inner_zero_right]
  refine sub_eq_zero.mp (ext_inner_right ℝ fun z => ?_)
  change ⟪C x,z⟫_ℝ = _
  rw [← adjoint_inner_right,hzero,inner_zero_left,inner_zero_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
