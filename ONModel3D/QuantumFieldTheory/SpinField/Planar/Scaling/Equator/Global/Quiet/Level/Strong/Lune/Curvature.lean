module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Other
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Meridian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A spherical frame at an annulus endpoint. The chosen pole points
north on the outer boundary and south on the inner boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric Biarc
open Loop (patch)
open Corner.Shape (radius)
open scoped RealInnerProductSpace

variable {z : ℝ × ℝ} {x : ℂ} {t : ℝ}

def sign (i : Bool) : ℝ := if i then 1 else -1

def curvature (i : Bool) (t : ℝ) := sign i * tan (π/2-t)

theorem sign_sq (i : Bool) : sign i ^ 2 = 1 := by cases i <;> norm_num [sign]

theorem curvature_eq (i : Bool) (t : ℝ) :
    curvature i t = sign i * cos t / sin t := by
  rw [curvature,tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,mul_div_assoc]

theorem shape_angle (ht : t ∈ interval) (hx : ‖x‖ = radius t) :
    Corner.Shape.angle x = t := by
  have hh := interval_in ht
  rw [Corner.Shape.angle,hx,radius,mul_div_cancel_left₀ _ two_ne_zero,
    arctan_tan (by linarith only [hh.1,pi_pos]) (by linarith only [hh.2]),
    mul_div_cancel₀ _ two_ne_zero]

theorem curvature_mem (i : Bool) (ht : t ∈ interval) : curvature i t ∈ Hinge.zone := by
  have hh := radius_bounds ht
  let x : ℂ := ↑(radius t)
  have hx : ‖x‖ = radius t := by
    rw [show x = ↑(radius t) from rfl,Complex.norm_real,Real.norm_of_nonneg (by linarith only [hh.1])]
  have hs : 1/11 ≤ sin t := by
    have h := Refined.Latitude.sin_angle x
    rw [shape_angle ht hx,hx] at h
    rw [h,le_div_iff₀ (by positivity)]
    linarith only [hh.1,mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2)]
  have hp : 0 < sin t := by linarith only [hs]
  have ha : |curvature i t| ≤ 11 := by
    rw [curvature_eq,abs_div,abs_mul,show |sign i| = 1 by cases i <;> norm_num [sign],
      one_mul,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hs,abs_cos_le_one t]
  exact abs_le.mp ha

def axis (i : Bool) (t : ℝ) := (sign i / sin t) • north

theorem axis_sq (i : Bool) (ht : t ∈ interval) :
    ⟪axis i t,axis i t⟫ = 1 + curvature i t ^ 2 := by
  have hs := sin_pos_of_pos_of_lt_pi (interval_in ht).1 (interval_in ht).2
  rw [axis,real_inner_smul_left,real_inner_smul_right,north_inner,
    show north 0 = 1 from rfl,curvature_eq]
  field_simp
  nlinarith only [sign_sq i,sin_sq_add_cos_sq t,congrArg (fun a => a * cos t ^ 2) (sign_sq i)]

theorem marker_height (hz : z ∈ patch) (i : End) :
    stereo (marker z i) 0 = cos (angle z i.1) := by
  rw [stereo_zero,← Refined.Latitude.cos_angle,shape_angle (angle_mem hz _) (marker_norm hz i)]

theorem axis_base (hz : z ∈ patch) (i : End) :
    ⟪axis i.1 (angle z i.1),stereo (marker z i)⟫ = curvature i.1 (angle z i.1) := by
  rw [axis,real_inner_smul_left,north_inner,marker_height hz,curvature_eq]
  ring

def oriented (hz : z ∈ patch) (i : End) : Frame where
  base := stereo (marker z i)
  normal := axis i.1 (angle z i.1) - curvature i.1 (angle z i.1) • stereo (marker z i)
  hand := 1
  bb := Chord.Mark.base_unit _
  nn := by
    have he := axis_base hz i
    have he' := (real_inner_comm _ _).trans he
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      he,he',Chord.Mark.base_unit,axis_sq _ (angle_mem hz _)]
    ring
  bn := by
    rw [inner_sub_right,real_inner_smul_right,Chord.Mark.base_unit,real_inner_comm,
      axis_base hz,mul_one,sub_self]
  hh := one_pow _

theorem score_eq (hz : z ∈ patch) (i : End) (x : ℂ) :
    (oriented hz i).score (curvature i.1 (angle z i.1)) (stereo x) =
      sign i.1 / sin (angle z i.1) * (stereo (marker z i) 0 - stereo x 0) := by
  have he : (oriented hz i).pole (curvature i.1 (angle z i.1)) = axis i.1 (angle z i.1) :=
    sub_add_cancel _ _
  rw [Frame.score,he,axis,real_inner_smul_left,north_inner,curvature_eq,marker_height hz]
  ring

theorem height_lt (x y : ℂ) : stereo x 0 < stereo y 0 ↔ ‖y‖ < ‖x‖ := by
  rw [stereo_zero,stereo_zero,div_lt_div_iff₀ (by positivity) (by positivity),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
