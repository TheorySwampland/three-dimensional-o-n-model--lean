module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cylinder.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Focus.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smooth deletion of a small ball about the selected pole. The
remaining source supplies the spatial gap on the local disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cylinder

open Critical MeasureTheory Real Set Metric
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped ENNReal

variable {Δ A δ t : ℝ} {F : Point 2 → ℝ} {z : Point 2}

open scoped ContDiff

def omitBall (z : Point 2) (δ : ℝ) (x : Point 2) :=
  smoothTransition ((radius (x-z)^2 - (δ/2)^2)/(δ/2)^2)

theorem smooth (z : Point 2) (δ : ℝ) : ContDiff ℝ ∞ (omitBall z δ) :=
  smoothTransition.contDiff.comp
    (((Sphere.smooth_radius.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)

theorem nonneg (z : Point 2) (δ : ℝ) (x : Point 2) : 0 ≤ omitBall z δ x :=
  smoothTransition.nonneg _

theorem le_one (z : Point 2) (δ : ℝ) (x : Point 2) : omitBall z δ x ≤ 1 :=
  smoothTransition.le_one _

theorem zero {x : Point 2} (h : radius (x-z) ≤ δ/2) : omitBall z δ x = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_)
    (sq_nonneg _))
  exact pow_le_pow_left₀ (sqrt_nonneg _) h 2

theorem one (hδ : 0 < δ) {x : Point 2} (h : δ ≤ radius (x-z)) : omitBall z δ x = 1 := by
  refine smoothTransition.one_of_one_le ((one_le_div (by positivity : 0 < (δ/2)^2)).mpr ?_)
  linarith only [sq_nonneg δ,pow_le_pow_left₀ hδ.le h 2]

theorem upper (h : Upper (3-Δ) A F) (z : Point 2) (δ : ℝ) :
    Upper (3-Δ) A (fun x => F x * omitBall z δ x) :=
  h.mul (smooth z δ).contDiffOn (nonneg _ _) (le_one _ _)

theorem removed (h : Upper (3-Δ) A F) (z : Point 2) (δ : ℝ) :
    Upper (3-Δ) A (fun x => F x * (1-omitBall z δ x)) :=
  h.mul (contDiffOn_const.sub (smooth z δ).contDiffOn)
    (fun _ => sub_nonneg.mpr (le_one _ _ _)) fun _ => sub_le_self _ (nonneg _ _ _)

def center (w : ℂ) (R : ℝ) := planeLift w + planeLift (Disk.pole R)

theorem outside (F : Point 2 → ℝ) (w : ℂ) (R : ℝ) :
    Focus.Outside R (fun x => F (x + planeLift w) * omitBall (center w R) (8*R) (x + planeLift w)) := by
  intro x _ hx
  by_contra! hh
  refine hx (mul_eq_zero_of_right _ (zero ?_))
  rw [center,add_comm x,add_sub_add_left_eq_sub]
  linarith only [hh]

theorem center_time (w : ℂ) (R : ℝ) : center w R 0 = 0 := by
  change (0:ℝ)+0 = 0
  exact zero_add _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cylinder
