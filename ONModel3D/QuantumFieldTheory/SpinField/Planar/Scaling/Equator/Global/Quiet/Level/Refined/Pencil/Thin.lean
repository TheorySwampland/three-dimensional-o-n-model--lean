module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both the diameter and the two cap scores are small on the short difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def reference (r : ℝ) := triple (cos r) 0 (sin r)

theorem reference_norm (r : ℝ) : ‖reference r‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,dot,
    Matrix.vec3_dotProduct]
  simp only [reference,triple_zero,triple_one,triple_two]
  linarith only [sin_sq_add_cos_sq r]

theorem radial_dot (r : ℝ) (x : Space) : ⟪x,reference r⟫ = radial r x := by
  rw [dot,Matrix.vec3_dotProduct]
  simp only [reference,triple_zero,triple_one,triple_two,radial]
  ring

theorem radial_top (hx : ‖x‖ = 1) (r : ℝ) : radial r x ≤ 1 := by
  rw [← radial_dot]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans_eq
    (by rw [hx,reference_norm,mul_one]))

theorem Small.level_error (ha : Small a) : 1-a^2 ≤ level a := by
  rw [← ha.level_sq,sq]
  exact mul_le_of_le_one_left (sqrt_nonneg _) ha.level_bounds.2

theorem shallow (ha : Small a) (hr : r ∈ widths) (hw : w ∈ left a r \ right a r) :
    level a < radial r (stereo w) := by
  have he : slope a (r-delta)*(level a-radial r (stereo w)) < inward r (stereo w) := hw.1
  have hv : inward r (stereo w) ≤ slope a (r+delta)*(level a-radial r (stereo w)) :=
    not_lt.mp hw.2
  by_contra! hh
  exact he.not_ge (hv.trans (mul_le_mul_of_nonneg_right (order ha hr) (sub_nonneg.mpr hh)))

theorem short (ha : Small a) (hr : r ∈ widths) (hw : w ∈ left a r \ right a r) :
    ‖stereo w-reference r‖ ≤ 2*a := by
  have hp := ha.1
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_sub_sq_real,reference_norm,
    stereo_unit,radial_dot]
  linarith only [shallow ha hr hw,ha.level_error,sq_nonneg a]

theorem near_plane (d : Plane a r u) (hw : w ∈ left a r \ right a r) :
    |mark a r u (stereo w)| ≤ 4*a^2 := by
  let b := level a-radial r (stereo w)
  have hb : b ≤ 0 := sub_nonpos.mpr (shallow d.small d.radius hw).le
  have ht : -(a^2) ≤ b := by
    unfold b
    linarith only [d.small.level_error,radial_top (stereo_unit w) r]
  have hl : slope a (r-delta)*b < inward r (stereo w) := hw.1
  have hr : inward r (stereo w) ≤ slope a (r+delta)*b := not_lt.mp hw.2
  have hs := d.small.slope_bounds (lowerPlane d.small d.radius).angle
  have hu := d.small.slope_bounds (upperPlane d.small d.radius).angle
  have hi : |inward r (stereo w)| ≤ 3*a^2 := by
    rw [abs_le]
    constructor <;> linarith only [hl,hr,ht,hb,sq_nonneg a,
      mul_le_mul_of_nonpos_right hs.2 hb,mul_le_mul_of_nonpos_right hu.1 hb]
  have he : mark a r u (stereo w) =
      depth a u * inward r (stereo w) - cos u*b := by
    unfold mark axis tilt inward b radial floorAt
    ring
  have hd := d.small.depth_bounds d.angle
  rw [he]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [hd.1] : 0 ≤ depth a u),
    abs_of_nonpos hb]
  linarith only [mul_le_of_le_one_left (abs_nonneg (inward r (stereo w))) (hd.2.trans (sin_le_one u)),
    mul_le_of_le_one_left (neg_nonneg.mpr hb) (abs_cos_le_one u),hi,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
