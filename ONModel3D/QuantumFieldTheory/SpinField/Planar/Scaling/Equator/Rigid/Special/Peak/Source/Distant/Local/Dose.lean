module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Restore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local dose is factored out before paying for either a change
of the source hole or a magnetic projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_zero expense)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

structure Dose (F : Frame) (z : Site) (f g : Point 2 → ℝ) (B r d : ℝ) : Prop where
  source : PositiveSource f B
  trial : PositiveSource g B
  size : d ∈ Ioc (0:ℝ) 1
  local_eq : ∀ y, dist y (F.position z) ≤ r → f y = d*g y

namespace Dose

variable (h : Dose F z f g B r d)
include h

theorem center (hr : 0 ≤ r) : f (F.position z) = d*g (F.position z) :=
  h.local_eq _ (by rwa [dist_self])

theorem removed (hu : 0 < u) (hr : 4*u ≤ r) :
    F.removed u z f = d • F.removed u z g := by
  funext y
  simp only [Frame.removed,Pi.smul_apply,smul_eq_mul]
  rcases le_total ‖y-F.position z‖ r with hy|hy
  · rw [h.local_eq _ (by rwa [dist_eq_norm]),mul_assoc]
  rw [cut_zero hu (hr.trans hy),mul_zero,mul_zero,mul_zero]

theorem band (hu : 0 < u) (hv : u ≤ v) (hr : 4*v ≤ r) :
    F.band u v z f = d • F.band u v z g := by
  unfold Frame.band Frame.blank
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,h.removed hu (by linarith only [hr,hv]),
    h.removed (hu.trans_le hv) hr,smul_sub]

theorem field (hu : 0 < u) (hv : u ≤ v) (hr : 4*v ≤ r) :
    F.field (F.band u v z f) = d • F.field (F.band u v z g) := by
  rw [h.band hu hv hr]
  funext τ
  simp only [Frame.field,Pi.smul_apply,smul_eq_mul,mul_assoc,MeasureTheory.integral_const_mul]

end Dose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
