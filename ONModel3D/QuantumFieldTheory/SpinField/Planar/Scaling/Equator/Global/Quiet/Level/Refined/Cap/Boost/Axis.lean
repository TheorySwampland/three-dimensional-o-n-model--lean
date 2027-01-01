module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Point
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Spatial directions in the Cartesian and null coordinates of the
same physical event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open UniqueCFT.Geometry.Wedge (Point ofSpaceTime boost)
open UniqueCFT.Geometry.Pulse (plane time position)
open UniqueCFT.Cap (rotate)
open Rigid.Special.Axis.Dilation (rotate_apply)
open Twist.Fan (point real imag)
open Real (sin cos)
open scoped Real ComplexConjugate

def event (t : ℝ) (z : ℂ) : Point := ofSpaceTime t z.im z.re

theorem event_plane (z : ℂ) : event 0 z = plane z := by
  simp only [event,ofSpaceTime,plane,sub_zero,add_zero]

theorem event_time (t : ℝ) (z : ℂ) : time (event t z) = t := by
  simp only [event,time,ofSpaceTime]
  ring

theorem event_position (t : ℝ) (z : ℂ) : position (event t z) = z := by
  refine Complex.ext rfl ?_
  simp only [event,position,ofSpaceTime]
  ring

theorem align (a t : ℝ) (z : ℂ) : rotate (a-π/2) (event t z) =
    ofSpaceTime t (conj (point a) * z).re (-(conj (point a) * z).im) := by
  ext <;> simp only [event,rotate_apply,ofSpaceTime,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,real,imag,Real.sin_sub_pi_div_two,Real.cos_sub_pi_div_two] <;>
    ring

theorem axis (a t r : ℝ) : rotate (a-π/2) (event t (r • point a)) = ofSpaceTime t r 0 := by
  have he : conj (point a) * point a = 1 := by
    rw [Complex.conj_mul',Twist.Fan.unit]
    norm_num
  rw [align,mul_smul_comm,he,Complex.smul_re,Complex.smul_im,Complex.one_re,Complex.one_im,
    smul_eq_mul,mul_one,smul_zero,neg_zero]

theorem return_axes (t r b : ℝ) :
    rotate (π/2) (ofSpaceTime t r (-b)) = event t ⟨r,b⟩ := by
  ext <;> simp only [event,rotate_apply,ofSpaceTime,Real.sin_pi_div_two,
    Real.cos_pi_div_two] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
