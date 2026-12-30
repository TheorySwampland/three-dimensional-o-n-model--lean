module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Height in the chart based at the first centre. The linear term
of the change is transverse to the meridian. The remaining longitudinal
term carries the factor cos s - 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

theorem pole (ht : θ ∈ belt) (hz : -1 < height θ 0 z) : 2 + axis θ*z ≠ 0 := by
  intro he
  have hn : 0 < ‖2+axis θ*z‖^2 + ‖z-2*axis θ‖^2 := by rw [mass]; positivity
  have h := mul_lt_mul_of_pos_left hz hn
  rw [height_mass ht,he,norm_zero] at h
  linarith only [h]

theorem back (q : ℝ) (z : ℂ) : center (-q) z = 2*(z-2*q)/(2+q*z) := by
  rw [center,Complex.ofReal_neg,mul_neg,neg_mul,sub_neg_eq_add,sub_eq_add_neg]

private theorem back_norm (hn : 2+q*z ≠ 0) :
    ‖center (-q) z‖^2 * ‖2+q*z‖^2 = 4 * ‖z-2*q‖^2 := by
  rw [back,norm_div,div_pow,div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne',
    norm_mul,mul_pow,Complex.norm_ofNat]
  norm_num

private theorem back_im (hn : 2+q*z ≠ 0) :
    (center (-q) z).im * ‖2+q*z‖^2 = 4*(1+q^2)*z.im := by
  have hp := (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
  rw [back,Complex.div_im,Complex.normSq_eq_norm_sq,sub_mul,
    div_mul_cancel₀ _ hp,div_mul_cancel₀ _ hp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem back_height (ht : θ ∈ belt) (hn : 2+axis θ*z ≠ 0) :
    cos (angle (center (-axis θ) z)) = height θ 0 z := by
  rw [cos_angle,div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
  have he := back_norm hn
  linarith only [he,height_mass ht z,congrArg (fun t : ℝ => t * height θ 0 z) he]

theorem back_across (hn : 2+q*z ≠ 0) : across (center (-q) z) = across z := by
  rw [across,across,div_eq_div_iff (by positivity) (by positivity)]
  apply mul_left_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
  linarith only [congrArg (fun t : ℝ => t * (4+‖z‖^2)) (back_im hn),
    congrArg (fun t : ℝ => t * z.im) (back_norm hn),
    congrArg (fun t : ℝ => t * z.im) (mass q z)]

theorem height_back (ht : θ ∈ belt) (hn : 2+axis θ*z ≠ 0) (s : ℝ) :
    let w := center (-axis θ) z
    height θ s z = cos (angle w) + sin θ * ((cos s-1)*along z) +
      sin (angle w) * (sin θ * (direction w:ℂ).im) * sin s := by
  dsimp only
  rw [height_eq,← back_height ht hn,← back_across hn,← across_angle]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
