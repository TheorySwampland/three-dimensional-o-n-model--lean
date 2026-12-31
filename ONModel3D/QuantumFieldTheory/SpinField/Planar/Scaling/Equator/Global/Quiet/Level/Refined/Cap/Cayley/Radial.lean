module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! On scalar sources the spatial reflection interchanges
interior and exterior. Reversing a dilation interchanges the two
radial normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical Critical.Interaction MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Cap.Scalar (Test)

variable {Q : FieldLaw 2} {c Δ r s : ℝ} (d : Scalar.Law Q c Δ)
    (a : Test Q c) {x : Point 2}

def radial := a.circle d 0 one_pos

theorem radial_value (x : Point 2) :
    (radial d a).f x = (height x)⁻¹ ^ (3-Δ) * a.f (Disk.turn 0 1 x) := by
  rw [radial]
  change Disk.circleTest Δ 0 one_pos a.f x = _
  rw [Disk.circleTest_apply Δ 0 one_pos a.inside,factor]

theorem vanishes (hx : x ∉ future) : a.f x = 0 := by
  by_contra hn
  exact hx (a.upper x (subset_closure hn))

theorem flip_value (x : Point 2) :
    (transform d a).f (flip x) = (transform d (radial d a)).f x := by
  by_cases hx : x ∈ future
  · rw [apply,apply,radial_value,flip_point hx,flip_weight hx,
      mul_rpow (pos hx).le (inv_nonneg.mpr (height_pos (upper hx)).le),mul_assoc]
  rw [vanishes _ (mt flip_upper.mp hx),vanishes _ hx]

theorem resize_value (hs : 0 < s) (x : Point 2) :
    (a.resize d.scales hs).f x = s^(3-Δ) * a.f (s • x) := by
  change Disk.stretch Δ hs a.f x = _
  rw [Disk.stretch_apply,← rpow_neg hs.le,neg_sub]

theorem inverse_scale (hs : 0 < s) (x : Point 2) :
    Disk.turn 0 1 (s⁻¹ • x) = s • Disk.turn 0 1 x := by
  rw [inverse,inverse,scaled,mul_inv,inv_pow,inv_inv,smul_smul,smul_smul]
  congr 1
  field_simp

theorem radial_resize (hs : 0 < s) :
    radial d (a.resize d.scales hs) = (radial d a).resize d.scales (inv_pos.mpr hs) := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  rw [radial_value,resize_value d,resize_value d,radial_value,inverse_scale hs,scaled,mul_inv,
    inv_pow,inv_inv,mul_rpow (sq_nonneg _) (inv_nonneg.mpr (show 0 ≤ height x from sq_nonneg _)),sq,
    mul_rpow hs.le hs.le,inv_rpow hs.le]
  have hh := (rpow_pos_of_pos hs (3-Δ)).ne'
  rw [← mul_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel_left₀ hh,mul_comm ((height x)⁻¹ ^ (3-Δ))]

theorem resize_twice (hr : 0 < r) (hs : 0 < s) :
    (a.resize d.scales hr).resize d.scales hs = a.resize d.scales (mul_pos hr hs) := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  rw [resize_value d,resize_value d,resize_value d,mul_rpow hr.le hs.le,smul_smul,
    ← mul_assoc,mul_comm (s^(3-Δ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
