module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Coordinate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Identify the explicit spacetime coordinates and their derivatives with the geometric boost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open UniqueCFT.Cap UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.GNS.Spectrum Real

private theorem rotate_ofSpaceTime (θ u z x : ℝ) :
    rotate θ (ofSpaceTime u z x) =
      ofSpaceTime u (z * cos θ - x * sin θ) (z * sin θ + x * cos θ) := by
  rw [rotate,SpatialRotation.coordinates,rotation_apply,Circle.coe_exp,
    Complex.mul_im,Complex.mul_re,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re,
    cos_neg,sin_neg]
  simp only [time,position,ofSpaceTime]
  ext <;> ring

private theorem rotate_symm_ofSpaceTime (θ u z x : ℝ) :
    (rotate θ).symm (ofSpaceTime u z x) =
      ofSpaceTime u (z * cos θ + x * sin θ) (x * cos θ - z * sin θ) := by
  apply (rotate θ).injective
  rw [Homeomorph.apply_symm_apply,rotate_ofSpaceTime]
  simp only [ofSpaceTime]
  ext
  · linear_combination -z * sin_sq_add_cos_sq θ
  · linear_combination -x * sin_sq_add_cos_sq θ
  · linear_combination -z * sin_sq_add_cos_sq θ

private theorem frame_ofSpaceTime (t θ u z x : ℝ) :
    frame t θ (ofSpaceTime u z x) = rotate θ (ofSpaceTime (u+t/2) (z-t/2) x) := by
  rw [frame_apply]
  apply congrArg (rotate θ)
  ext <;> simp [ofSpaceTime]
  ring

private theorem frame_symm_ofSpaceTime (t θ u z x : ℝ) :
    (frame t θ).symm (ofSpaceTime u z x) =
      ofSpaceTime (u-t/2) (z * cos θ + x * sin θ + t/2) (x * cos θ - z * sin θ) := by
  rw [frame_symm_apply,rotate_symm_ofSpaceTime]
  ext <;> simp [ofSpaceTime]
  ring

theorem boost_ofSpaceTime (s u z x : ℝ) :
    boost (exp s) (ofSpaceTime u z x) =
      ofSpaceTime (u * cosh s + z * sinh s) (z * cosh s + u * sinh s) x := by
  simp only [boost,ofSpaceTime,cosh_eq,sinh_eq,exp_neg,div_eq_mul_inv]
  ext <;> ring

/-- The ordinary null-coordinate boost transported into the physical frame. -/
theorem flow_coordinates (t θ s u z x : ℝ) :
    flow t θ s (ofSpaceTime u z x) =
      ofSpaceTime (coordinates t θ s u z x).1 (coordinates t θ s u z x).2.1
        (coordinates t θ s u z x).2.2 := by
  rw [flow,frame_symm_ofSpaceTime,boost_ofSpaceTime,frame_ofSpaceTime,rotate_ofSpaceTime]
  simp only [coordinates,ofSpaceTime]
  ext
  · linear_combination z * sin_sq_add_cos_sq θ
  · linear_combination x * sin_sq_add_cos_sq θ
  · linear_combination z * sin_sq_add_cos_sq θ

/-- Time and the two space coordinates differentiated in logarithmic boost time at zero. -/
theorem flow_derivatives (t θ u z x : ℝ) :
    HasDerivAt (fun s => time (flow t θ s (ofSpaceTime u z x)))
      (z * cos θ + x * sin θ + t/2) 0 ∧
    HasDerivAt (fun s => (position (flow t θ s (ofSpaceTime u z x))).im) ((u-t/2) * cos θ) 0 ∧
    HasDerivAt (fun s => (position (flow t θ s (ofSpaceTime u z x))).re) ((u-t/2) * sin θ) 0 := by
  have ht (a b c : ℝ) : time (ofSpaceTime a b c) = a := by
    simp only [time,ofSpaceTime]
    ring
  have hz (a b c : ℝ) : (position (ofSpaceTime a b c)).im = b := by
    simp only [position,ofSpaceTime]
    ring
  have hx (a b c : ℝ) : (position (ofSpaceTime a b c)).re = c := rfl
  simpa only [flow_coordinates,ht,hz,hx] using coordinate_derivatives t θ u z x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
