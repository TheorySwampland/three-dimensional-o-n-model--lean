module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace radial cuts by circles so that the usual planar seam
and clearance estimates apply without extra hypotheses on straight
supports. The angular offset on each circle of the annulus is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Metric

variable {u r t s θ δ : ℝ} {z : ℂ}

/-- A radial parametrization of the unit circle. -/
def point (t : ℝ) : ℂ := Circle.exp t

theorem unit (t : ℝ) : ‖point t‖ = 1 := Circle.norm_coe _

theorem real (t : ℝ) : (point t).re = cos t := by
  rw [point,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,
    Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]

theorem imag (t : ℝ) : (point t).im = sin t := by
  rw [point,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,
    Complex.I_im,mul_one,zero_mul,add_zero,zero_add]

theorem periodic (t : ℝ) : point (t+2*π) = point t :=
  Complex.ext (by rw [real,real,cos_add_two_pi]) (by rw [imag,imag,sin_add_two_pi])

theorem near (s t : ℝ) : dist (point s) (point t) ≤ 2*|s-t| := by
  rw [dist_eq_norm,two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,real,real,imag,imag]
  exact add_le_add (abs_cos_sub_cos_le ..) (abs_sin_sub_sin_le ..)

theorem polar (z : ℂ) (hδ : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ θ ∈ Ioc (-δ) (2*π-δ), z = ‖z‖ • point θ := by
  have he : z = ‖z‖ • point z.arg := by
    rw [point,Circle.coe_exp,Complex.real_smul]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  by_cases h : -δ < z.arg
  · exact ⟨_,⟨h,by linarith only [pi_gt_three,hu,Complex.arg_le_pi z]⟩,he⟩
  exact ⟨z.arg+2*π,⟨by linarith only [hδ,pi_pos,Complex.neg_pi_lt_arg z],
    by linarith only [h]⟩,by rw [periodic]; exact he⟩

theorem from_circle (hr : r ≤ 1) (hu : 1-u ≤ r) (θ t : ℝ) :
    dist (r • point θ) (point t) ≤ u + 2*|θ-t| := by
  refine (dist_triangle _ (point θ) _).trans (add_le_add ?_ (near θ t))
  rw [dist_eq_norm,show r • point θ - point θ = (r-1) • point θ by rw [sub_smul,one_smul],norm_smul,unit,mul_one,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hr)]
  linarith only [hu]

/-- Offset of either circular cut from a radial ray. -/
theorem offset (hu : 0 < u) (hl : u ≤ 1/8) (hr : r ∈ Icc (1-u) 1) :
    ∃ δ ∈ Icc 0 (4*u), 2*r*sin δ = 1-r^2 := by
  have hp : 0 < 2*r := by linarith only [hl,hr.1]
  let t := (1-r^2)/(2*r)
  have ht : 0 ≤ t := div_nonneg (by nlinarith only [hr.2,hr.1,hl]) hp.le
  have h₂ : t ≤ 2*u := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr.1 hu.le,sq_nonneg (1-r),
      hr.1,mul_le_mul_of_nonneg_left hl hu.le]
  have h₃ : sin (arcsin t) = t := sin_arcsin (by linarith only [ht]) (by linarith only [hl,h₂])
  have h₄ := arcsin_nonneg.mpr ht
  refine ⟨arcsin t,⟨h₄,?_⟩,by rw [h₃]; exact mul_div_cancel₀ _ hp.ne'⟩
  have hk := mul_le_sin h₄ (arcsin_le_pi_div_two t)
  rw [h₃] at hk
  have hh : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  linarith only [mul_le_mul_of_nonneg_right hh h₄,hk,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
