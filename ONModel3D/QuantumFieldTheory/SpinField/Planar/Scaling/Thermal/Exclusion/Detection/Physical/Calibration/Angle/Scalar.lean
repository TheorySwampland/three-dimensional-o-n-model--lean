module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dagger

/-! An operator on the Haar square commuting with the finite digit
algebra has constant diagonal on every angular partition. It is
therefore a scalar on the whole square. -/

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

theorem piece_adjoint (x y : Row s) :
    adjoint (piece hν x y) = piece hν y x := by
  rw [piece,piece,← ContinuousLinearMap.star_eq_adjoint,← Edge.digit_star,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one]

theorem entry_adjoint (x y : Row s) : adjoint (entry hν hh x y) = entry hν hh y x := by
  unfold entry Positive.Extension.reduce
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,realPlane_adjoint,piece_adjoint]
  rfl

variable {Y : Positive.Square.Map h}
    (hc : ∀ (s : Finset Bit), Within h s → ∀ x y : Row s, ∀ u,
      Y (entry hν hh x y u) = entry hν hh x y (Y u))

include hc

private theorem same_flag (hs : Within h s) (x y : Row s) :
    ⟪flag hs x,Y (flat h)⟫_ℝ = ⟪flag hs y,Y (flat h)⟫_ℝ := by
  calc
    _ = ⟪entry hν hh x y (flat h),Y (flat h)⟫_ℝ := by rw [entry_flat hν hh hs]
    _ = ⟪flat h,Y (flag hs y)⟫_ℝ := by
      rw [← adjoint_inner_right,entry_adjoint,← hc _ hs,entry_flat hν hh hs]
    _ = ⟪entry hν hh y y (flat h),Y (flat h)⟫_ℝ := by
      rw [← adjoint_inner_right,entry_adjoint,← hc _ hs,entry_flat hν hh hs]
    _ = _ := by rw [entry_flat hν hh hs]

private theorem scalar_flat :
    Y (flat h) = ⟪flat h,Y (flat h)⟫_ℝ • flat h := by
  let c := ⟪flat h,Y (flat h)⟫_ℝ
  let v := Y (flat h) - c • flat h
  apply sub_eq_zero.mp
  refine flag_total v fun s hs x => ?_
  have hm (y : Row s) : ⟪flag hs y,v⟫_ℝ = ⟪flag hs x,v⟫_ℝ := by
    have he : ⟪flag hs y,flat h⟫_ℝ = ⟪flag hs x,flat h⟫_ℝ :=
      same_flag hν hh (Y := 1) (fun _ _ _ _ _ => rfl) hs y x
    unfold v
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      he,same_flag hν hh hc hs y x]
  have hz : ⟪flat h,v⟫_ℝ = 0 := by
    unfold v c
    rw [inner_sub_right,real_inner_smul_right,flat_inner,mul_one,sub_self]
  rw [← sum_flag hs,sum_inner] at hz
  simp only [hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem scalar_of_entries :
    ∃ c : ℝ, ∀ u, Y u = c • u := by
  let c := ⟪flat h,Y (flat h)⟫_ℝ
  refine ⟨c,fun u => ext_inner_right ℝ fun v => ?_⟩
  have he : adjoint Y v = c • v := by
    refine sub_eq_zero.mp (flag_total _ fun s hs x => ?_)
    have hg : Y (flag hs x) = c • flag hs x := by
      rw [← entry_flat hν hh hs x x,hc _ hs,scalar_flat hν hh hc,map_smul]
    rw [inner_sub_right,adjoint_inner_right,hg,real_inner_smul_left,
      real_inner_smul_right,sub_self]
  rw [← adjoint_inner_right,he,real_inner_smul_left,real_inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
