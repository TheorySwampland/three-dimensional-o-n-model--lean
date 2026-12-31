module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cylinder.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pulling the deleted angular sector back to the original
coordinates cuts a strip of height at most twice the radius
times the angular width on the selected ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Shade

open Critical MeasureTheory Real Set Metric
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped ENNReal

variable {Δ A δ t : ℝ} {F : Point 2 → ℝ} {z : Point 2}

open Disk (turn factor pole circle_pos)
open Cylinder (omitBall)
open Planar.Recovery.Plane (past halfSpace recordSpace)
open Critical.Interaction (Scales)
open scoped ContDiff

variable {Q : FieldLaw 2} {c σ L e : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ}
    {X Y U V : Lp ℝ 2 Q.toMeasure}

def invert (L : ℝ) (x : Point 2) := turn (pole L) (sqrt 2*L) x

theorem smooth (L : ℝ) : ContDiffOn ℝ ∞ (invert L) future := Disk.turn_smooth _ _

theorem into (hL : 0 < L) {x : Point 2} (hx : x ∈ future) : invert L x ∈ future :=
  Disk.turn_future _ (circle_pos hL) hx

theorem twice (hL : 0 < L) {x : Point 2} (hx : x ∈ future) : invert L (invert L x) = x := by
  let w := pole L
  let b := sqrt 2*L
  have hb : 0 < b := circle_pos hL
  have hh := Disk.centre_pos w hx
  have he : factor w b (turn w b x) * factor w b x = 1 := by
    rw [factor,Disk.turn_radius w hb hx,factor]
    field_simp
  change turn w b (turn w b x) = x
  rw [turn,show turn w b x - planeLift w = factor w b x • (x-planeLift w) from
    add_sub_cancel_right _ _,smul_smul,he,one_smul,sub_add_cancel]

def deleted (L t : ℝ) (F : Point 2 → ℝ) (x : Point 2) :=
  F x * (1-mask t (invert L x))

theorem upper (hL : 0 < L) (h : Upper (3-Δ) A F) (t : ℝ) : Upper (3-Δ) A (deleted L t F) :=
  h.mul (contDiffOn_const.sub ((mask_smooth t).comp (smooth L) (fun _ hx => into hL hx)))
    (fun _ => sub_nonneg.mpr (mask_le _ _)) fun _ => sub_le_self _ (mask_nonneg _ _)

theorem thin (hL : 0 < L) (ht : 0 < t) {x : Point 2} (hx : x ∈ future)
    (hi : x 2 ≤ L) (he : deleted L t F x ≠ 0) : x 0 ≤ t*(2*L) := by
  by_contra! hh
  have hm : mask t (invert L x) = 1 := by
    apply mask_one (into hL hx)
    let a := factor (pole L) (sqrt 2*L) x
    have ha : 0 < a := Disk.factor_pos _ (circle_pos hL) hx
    change t*(a*(x 2 - -L) + -L) ≤ a*(x 0-0)+0
    linarith only [mul_lt_mul_of_pos_left hh ha,mul_le_mul_of_nonneg_left hi (mul_pos ht ha).le,
      mul_pos ht hL]
  apply he
  rw [deleted,hm,sub_self,mul_zero]

theorem identity (hL : 0 < L) (t d : ℝ) (F : Point 2 → ℝ) :
    Focus.source L d (deleted L t F) = fun x => Focus.source L d F x * (1-mask t x) := by
  funext x
  by_cases hx : x ∈ future
  · rw [Focus.source,Focus.source,Inversion.density_eq _ _ _ _ _ hx,
      Inversion.density_eq _ _ _ _ _ hx,deleted,mul_assoc]
    rw [show turn (pole L) (sqrt 2*L) x = invert L x from rfl,twice hL hx]
  rw [Focus.source,Focus.source,Inversion.density,Inversion.density,
    indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Shade
