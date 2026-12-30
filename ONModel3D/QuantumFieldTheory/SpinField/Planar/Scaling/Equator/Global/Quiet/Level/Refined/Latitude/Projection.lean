module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cartesian coordinates of the unit vector represented by z. The
component transverse to the first meridian is unchanged on moving
the initial latitude centre to the pole. -/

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

def along (z : ℂ) : ℝ := 4*z.re/(4+‖z‖^2)

def across (z : ℂ) : ℝ := 4*z.im/(4+‖z‖^2)

theorem along_le (z : ℂ) : |along z| ≤ 1 := by
  rw [along,abs_div,abs_of_pos (by positivity : 0 < 4+‖z‖^2),
    div_le_iff₀ (by positivity),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [Complex.abs_re_le_norm z,sq_nonneg (‖z‖-2)]

theorem across_le (z : ℂ) : |across z| ≤ 1 := by
  rw [across,abs_div,abs_of_pos (by positivity : 0 < 4+‖z‖^2),
    div_le_iff₀ (by positivity),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [Complex.abs_im_le_norm z,sq_nonneg (‖z‖-2)]

theorem angle_range (z : ℂ) : angle z ∈ Ico 0 π := by
  refine ⟨mul_nonneg zero_le_two (arctan_nonneg.mpr (by positivity)),?_⟩
  unfold angle
  linarith only [arctan_lt_pi_div_two (‖z‖/2)]

theorem cos_angle (z : ℂ) : cos (angle z) = (4-‖z‖^2)/(4+‖z‖^2) := by
  rw [angle,cos_two_mul,cos_sq_arctan]
  field_simp
  ring

theorem sin_angle (z : ℂ) : sin (angle z) = 4*‖z‖/(4+‖z‖^2) := by
  rw [angle,sin_two_mul,sin_arctan,cos_arctan,mul_assoc,div_mul_div_comm,
    ← sq,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem across_angle (z : ℂ) :
    sin (angle z) * (direction z : ℂ).im = across z := by
  have hi := congrArg Complex.im (norm_mul_direction z)
  rw [Complex.im_ofReal_mul] at hi
  rw [sin_angle,across,div_mul_eq_mul_div,mul_assoc,hi]

theorem height_eq (θ s : ℝ) (z : ℂ) :
    height θ s z = height θ 0 z +
      sin θ * ((cos s - 1)*along z + sin s*across z) := by
  rw [height,height,cos_zero,sin_zero,along,across]
  ring

private theorem base_norm (q : ℝ) (z : ℂ) :
    ‖2+q*z‖^2 = 4+4*q*z.re+q^2*‖z‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private theorem top_norm (q : ℝ) (z : ℂ) :
    ‖z - 2*q‖^2 = ‖z‖^2 - 4*q*z.re + 4*q^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem mass (q : ℝ) (z : ℂ) :
    ‖2+q*z‖^2 + ‖z-2*q‖^2 = (1+q^2)*(4+‖z‖^2) := by
  rw [base_norm,top_norm]
  ring

theorem height_mass (ht : θ ∈ belt) (z : ℂ) :
    (‖2+axis θ*z‖^2 + ‖z-2*axis θ‖^2) * height θ 0 z =
      ‖2+axis θ*z‖^2 - ‖z-2*axis θ‖^2 := by
  obtain ⟨hs,hc⟩ := axis_values ht
  rw [mass,height,cos_zero,sin_zero,base_norm,top_norm,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  linarith only [hc,congrArg (fun t : ℝ => t * ‖z‖^2) hc,congrArg (fun t : ℝ => t * z.re) hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
