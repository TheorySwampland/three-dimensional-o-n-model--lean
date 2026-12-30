module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The height of a point turning about the origin has velocity
equal to its horizontal coordinate. This controls the motion of
a thin strip on the forward arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set

def spin (t : ℝ) (z : ℂ) := (Circle.exp t : ℂ) * z

theorem spin_zero (z : ℂ) : spin 0 z = z := by
  rw [spin,Circle.exp_zero,Circle.coe_one,one_mul]

theorem spin_add (s t : ℝ) (z : ℂ) : spin (s+t) z = spin s (spin t z) := by
  rw [spin,spin,spin,Circle.exp_add,Circle.coe_mul,mul_assoc]

theorem spin_undo (t : ℝ) (z : ℂ) : spin (-t) (spin t z) = z := by
  rw [← spin_add,neg_add_cancel,spin_zero]

theorem spin_redo (t : ℝ) (z : ℂ) : spin t (spin (-t) z) = z := by
  rw [← spin_add,add_neg_cancel,spin_zero]

theorem spin_norm (t : ℝ) (z : ℂ) : ‖spin t z‖ = ‖z‖ := by
  rw [spin,norm_mul,Circle.norm_coe,one_mul]

theorem spin_re (t : ℝ) (z : ℂ) :
    (spin t z).re = cos t*z.re - sin t*z.im := by
  rw [spin,Complex.mul_re,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

theorem spin_im (t : ℝ) (z : ℂ) :
    (spin t z).im = cos t*z.im + sin t*z.re := by
  rw [spin,Complex.mul_im,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

theorem spin_near (t : ℝ) (z : ℂ) : ‖spin t z-z‖ ≤ |t| *‖z‖ := by
  rw [spin,← sub_one_mul,norm_mul,Circle.coe_exp,mul_comm (t:ℂ)]
  exact mul_le_mul_of_nonneg_right
    (norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs t)) (norm_nonneg _)

theorem spin_step (s t : ℝ) (z : ℂ) :
    ‖spin t z-spin s z‖ ≤ |t-s| *‖z‖ := by
  have h := spin_near (t-s) (spin s z)
  rwa [← spin_add,sub_add_cancel,spin_norm] at h

theorem spin_delta_re (t : ℝ) (z : ℂ) : |(spin t z).re-z.re| ≤ |t| *‖z‖ := by
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (spin_near t z)

theorem spin_delta_im (t : ℝ) (z : ℂ) : |(spin t z).im-z.im| ≤ |t| *‖z‖ := by
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (spin_near t z)

theorem spin_mean {s t : ℝ} (hst : s < t) (z : ℂ) :
    ∃ u ∈ Ioo s t, (spin t z).im - (spin s z).im = (t-s)*(spin u z).re := by
  have hh (u : ℝ) : HasDerivAt (fun a => (spin a z).im) (spin u z).re u := by
    simp only [spin_im,spin_re]
    convert ((hasDerivAt_cos u).mul_const z.im).add ((hasDerivAt_sin u).mul_const z.re) using 1
    ring
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun a => (spin a z).im)
    (fun a => (spin a z).re) hst (fun a _ => (hh a).continuousAt.continuousWithinAt)
      (fun a _ => hh a)
  exact ⟨u,hu,((eq_div_iff (sub_pos.mpr hst).ne').mp he).symm.trans (mul_comm ..)⟩

theorem spin_image (t : ℝ) (D : Set ℂ) : spin t '' D = spin (-t) ⁻¹' D := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [mem_preimage,spin_undo]
  exact fun h => ⟨spin (-t) z,h,spin_redo t z⟩

theorem spin_continuous (t : ℝ) : Continuous (spin t) := continuous_const.mul continuous_id

theorem spin_open (t : ℝ) {D : Set ℂ} (hd : IsOpen D) : IsOpen (spin t '' D) := by
  rw [spin_image]
  exact hd.preimage (spin_continuous _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
