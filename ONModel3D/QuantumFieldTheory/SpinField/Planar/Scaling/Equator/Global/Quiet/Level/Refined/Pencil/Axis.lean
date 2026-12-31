module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The tilted spherical planes in fixed stereographic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def axis (a r u : ℝ) := cos u*cos r + depth a u*sin r
def tilt (a r u : ℝ) := cos u*sin r - depth a u*cos r
def floorAt (a u : ℝ) := cos u * level a

theorem axis_eq (a r u : ℝ) : axis a r u = cos (u-r) - loss a u*sin r := by
  rw [axis,loss,cos_sub]
  ring

theorem tilt_eq (a r u : ℝ) : tilt a r u = -sin (u-r) + loss a u*cos r := by
  rw [tilt,loss,sin_sub]
  ring

theorem membership (ha : Small a) (hu : Band u) :
    w ∈ cap a r u ↔ floorAt a u < axis a r u*stereo w 0 + tilt a r u*stereo w 2 := by
  have hv : 0 < depth a u := lt_of_lt_of_le (by norm_num) (ha.depth_bounds hu).1
  rw [cap,mem_ofPred_eq,slope,div_mul_eq_mul_div,div_lt_iff₀ hv,
    floorAt,axis,tilt,radial,inward]
  constructor <;> intro h <;> linarith only [h]

theorem axis_unit (ha : Small a) (hu : Band u) (r : ℝ) :
    axis a r u ^ 2 + tilt a r u ^ 2 = level a ^ 2 := by
  rw [axis,tilt]
  calc
    _ = (cos u ^ 2 + depth a u ^ 2)*(sin r ^ 2+cos r ^ 2) := by ring
    _ = _ := by
      rw [sin_sq_add_cos_sq,mul_one,ha.depth_sq hu,ha.level_sq]
      linarith only [sin_sq_add_cos_sq u]

theorem floor_range (ha : Small a) (hu : Band u) : floorAt a u ∈ Icc (84/100) (90/100) := by
  have hp := ha.level_bounds
  have hu' := hu.cos_range
  exact ⟨(by norm_num : (84:ℝ)/100 ≤ 85/100*(999/1000)).trans
    (mul_le_mul hu'.1 hp.1 (by norm_num) (by linarith only [hu'.1])),
    (mul_le_of_le_one_right (show 0 ≤ cos u by linarith only [hu'.1]) hp.2).trans hu'.2⟩

structure Plane (a r u : ℝ) : Prop where
  small : Small a
  radius : r ∈ widths
  change : |u-r| ≤ delta

theorem lowerPlane (ha : Small a) (hr : r ∈ widths) : Plane a r (r-delta) :=
  ⟨ha,hr,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by norm_num [delta])]⟩

theorem upperPlane (ha : Small a) (hr : r ∈ widths) : Plane a r (r+delta) :=
  ⟨ha,hr,by rw [add_sub_cancel_left,abs_of_pos (by norm_num [delta])]⟩

namespace Plane

theorem angle (d : Plane a r u) : Band u :=
  by simpa only [show r+(u-r) = u by ring] using shifted d.radius d.change

theorem axis_range (d : Plane a r u) : axis a r u ∈ Icc (99/100) 1 := by
  have h := d.change
  unfold delta at h
  have hu := d.small.loss_bounds d.angle
  have hv := (band d.radius).sin_range
  rw [axis_eq]
  constructor
  · have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    linarith only [hs,one_sub_sq_div_two_le_cos (x := u-r),d.small.squared,
      mul_le_of_le_one_right hu.1 (sin_le_one r),hu.2]
  exact (sub_le_self _ (mul_nonneg hu.1 (by linarith only [hv.1]))).trans (cos_le_one _)

theorem tilt_bound (d : Plane a r u) : |tilt a r u| ≤ 9/1000 := by
  have h := d.change
  unfold delta at h
  rw [tilt_eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg (d.small.loss_bounds d.angle).1]
  linarith only [(abs_sin_le_abs : |sin (u-r)| ≤ |u-r|),h,mul_le_of_le_one_right
    (d.small.loss_bounds d.angle).1 (abs_cos_le_one r),(d.small.loss_bounds d.angle).2,
    d.small.squared]

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
