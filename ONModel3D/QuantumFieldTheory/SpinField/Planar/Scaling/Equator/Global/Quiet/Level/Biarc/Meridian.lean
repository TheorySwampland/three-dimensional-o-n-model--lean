module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Spin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Relation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The elementary fractional linear changes of chart act on
stereographic coordinates as the corresponding real rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Set
open Refined.Latitude (center back back_norm back_across base_norm top_norm mass)
open scoped RealInnerProductSpace

def north : Space := triple 1 0 0

theorem north_inner (x : Space) : ⟪north,x⟫ = x 0 := by
  rw [dot,Matrix.vec3_dotProduct,north,triple_zero,triple_one,triple_two]
  ring

theorem stereo_axial (u : Circle) (z : ℂ) :
    stereo ((u:ℂ)*z) = (Turn.axial u).act (stereo z) := by
  simp only [Turn.axial,Turn.longitude]
  apply space_ext <;>
    simp only [triple_zero,triple_one,triple_two,stereo_zero,stereo_one,stereo_two,norm_mul,
      Circle.norm_coe,one_mul,Complex.mul_re,Complex.mul_im] <;> ring

variable {q : ℝ} {z : ℂ}

private theorem back_re (hn : 2+q*z ≠ 0) :
    (center (-q) z).re * ‖2+q*z‖^2 = 4*(1-q^2)*z.re - 2*q*(4-‖z‖^2) := by
  have hp := (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
  rw [back,Complex.div_re,Complex.normSq_eq_norm_sq,add_mul,
    div_mul_cancel₀ _ hp,div_mul_cancel₀ _ hp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem stereo_back (hn : 2+q*z ≠ 0) :
    stereo (center (-q) z) = (Turn.tilt (-q)).act (stereo z) := by
  have hp := (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
  have hi : (4+‖center (-q) z‖^2)*‖2+q*z‖^2 = 4*(1+q^2)*(4+‖z‖^2) := by
    linarith only [back_norm hn,mass q z]
  have hj : (4-‖center (-q) z‖^2)*‖2+q*z‖^2 =
      4*((1-q^2)*(4-‖z‖^2)+8*q*z.re) := by
    rw [sub_mul,back_norm hn,base_norm,top_norm]
    ring
  simp only [Turn.tilt,Turn.meridian]
  apply space_ext
  · rw [triple_zero,stereo_zero,stereo_zero,stereo_one,
      ← mul_div_mul_right (4-‖center (-q) z‖^2) _ hp,hj,hi,neg_sq]
    field_simp
    ring
  · rw [triple_one,stereo_zero,stereo_one,stereo_one,
      ← mul_div_mul_right (4*(center (-q) z).re) _ hp,mul_assoc,back_re hn,hi,neg_sq]
    field_simp
    ring
  · exact back_across hn

theorem stereo_center (hn : 2-q*z ≠ 0) :
    stereo (center q z) = (Turn.tilt q).act (stereo z) := by
  have hd : 2+(-q:ℝ)*z ≠ 0 := by simpa only [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] using hn
  simpa only [neg_neg] using stereo_back hd

theorem north_height (q : ℝ) (z : ℂ) :
    (1+⟪(Turn.tilt q).act north,stereo z⟫) * ((1+q^2)*(4+‖z‖^2)) = 2*‖2+q*z‖^2 := by
  rw [base_norm,stereo_inner]
  simp only [Turn.tilt,Turn.meridian,north,triple_zero,triple_one,triple_two]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
