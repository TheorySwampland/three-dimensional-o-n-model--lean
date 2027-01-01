module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Trial.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A centered cap inversion on the spherically invariant compact source gives the same unit chart as the complementary radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reciprocal

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r k : ℝ} {w : ℂ} {d : Scalar.Law Q c Δ}

theorem fixed (d : Scalar.Law Q c Δ) (hT : 1 ≤ T) (n : ℕ) (w : ℂ)
    (hk : 0 < k) (he : k^2 = 4 + ‖w‖^2) :
    (Trial.cut d hT n).circle d w hk = Trial.cut d hT n := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  by_cases hx : x ∈ future
  · change Disk.circleTest Δ w hk (Trial.cut d hT n).f x = _
    rw [Disk.circleTest_apply Δ w hk (Trial.cut d hT n).inside]
    exact (Collar.fixed (3-Δ) T n w he x hx).symm
  rw [Cayley.vanishes _ hx,Cayley.vanishes _ hx]

theorem factor (w : ℂ) (hR : 0 < R) (hr : 0 < r)
    (he : R*r = k^2) (x : Point 2) :
    R * Disk.factor w R (R • x + planeLift w) =
      r * Disk.factor w k (r • x + planeLift w) := by
  rw [Disk.factor,Disk.factor,add_sub_cancel_right,add_sub_cancel_right,
    Stress.Geometry.interaction_radius,Stress.Geometry.interaction_radius,
    Stress.Geometry.radius_smul hR.le,Stress.Geometry.radius_smul hr.le,← he]
  by_cases h : QFTInfra.Foundation.radius x = 0
  · simp [h]
  field_simp

theorem point (w : ℂ) (hR : 0 < R) (hr : 0 < r) (he : R*r = k^2) (x : Point 2) :
    Disk.turn w R (R • x + planeLift w) = Disk.turn w k (r • x + planeLift w) := by
  rw [Disk.turn,Disk.turn,add_sub_cancel_right,add_sub_cancel_right,smul_smul,smul_smul,
    mul_comm _ R,factor w hR hr he,mul_comm r]

theorem chart (d : Scalar.Law Q c Δ) (a : Test Q c) (w : ℂ)
    (hR : 0 < R) (hr : 0 < r) (hk : 0 < k) (he : R*r = k^2) :
    near d w hR (a.circle d w hR) = near d w hr (a.circle d w hk) := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  rw [Port.coordinates,Port.coordinates,Disk.centreTest_apply,Disk.centreTest_apply]
  change _ * Disk.circleTest Δ w hR a.f _ = _ * Disk.circleTest Δ w hk a.f _
  have hp (u v : ℝ) : 0 ≤ Disk.factor w v (u • x + planeLift w) :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [Disk.circleTest_apply Δ w hR a.inside,Disk.circleTest_apply Δ w hk a.inside,
    ← Real.rpow_neg hR.le,← Real.rpow_neg hr.le,neg_sub,
    ← mul_assoc,← mul_assoc,← Real.mul_rpow hR.le (hp _ _),← Real.mul_rpow hr.le (hp _ _),
    factor w hR hr he,point w hR hr he]

def radius (w : ℂ) (R : ℝ) := (4+‖w‖^2)/R

theorem pos (w : ℂ) (hR : 0 < R) : 0 < radius w R := by
  unfold radius
  positivity

theorem normalized (d : Scalar.Law Q c Δ) (hT : 1 ≤ T) (n : ℕ) (w : ℂ)
    (hR : 0 < R) :
    near d w hR ((Trial.cut d hT n).circle d w hR) =
      near d w (pos w hR) (Trial.cut d hT n) := by
  have hk : 0 < √(4+‖w‖^2) := by positivity
  have he : (√(4+‖w‖^2))^2 = 4+‖w‖^2 := Real.sq_sqrt (by positivity)
  have hh : R * radius w R = (√(4+‖w‖^2))^2 := (mul_div_cancel₀ _ hR.ne').trans he.symm
  rw [chart d _ w hR (pos w hR) hk hh,fixed d hT n w hk he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reciprocal
end
