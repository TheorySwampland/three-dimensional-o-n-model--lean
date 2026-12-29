module

public import UniqueCFT.Analysis.Modular.Borchers.Strip
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded holomorphic function from the upper half-plane to the closed
strip of height π. It is real on one half-line, and its imaginary part
grows linearly with the height above the real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite

open UniqueCFT.Modular.Borchers (strip)
open Complex Set
open scoped Real

/-- The square root on the closed upper half-plane, turned by one eighth. -/
def root (w : ℂ) : ℂ := (-(2*I) * w)^(2⁻¹ : ℂ)

theorem root_sq (w : ℂ) : root w ^ 2 = -(2*I) * w := by
  simpa only [root, Nat.cast_ofNat] using cpow_nat_inv_pow (-(2*I) * w) two_ne_zero

theorem root_re (w : ℂ) : 0 ≤ (root w).re := by
  rw [root, cpow_inv_two_re]
  exact Real.sqrt_nonneg _

private theorem rotated (w : ℂ) : (-(2*I) * w).re = 2 * w.im := by simp

theorem root_diff : DifferentiableOn ℂ root {w : ℂ | 0 < w.im} := by
  intro w hw
  refine (DifferentiableAt.cpow_const (by fun_prop) (Or.inl ?_)).differentiableWithinAt
  rw [rotated]
  exact mul_pos two_pos hw

theorem root_cont : ContinuousOn root {w : ℂ | 0 ≤ w.im} := by
  intro w hw
  have h := continuousAt_cpow_const_of_re_pos (z := -(2*I) * w) (w := (2⁻¹ : ℂ))
    (Or.inl (by rw [rotated]; exact mul_nonneg zero_le_two hw)) (by norm_num)
  exact (ContinuousAt.comp (f := fun w : ℂ => -(2*I) * w) h
    (by fun_prop)).continuousWithinAt

theorem root_square (w : ℂ) :
    (root w).re^2 - (root w).im^2 = 2 * w.im ∧ (root w).re * (root w).im = -w.re := by
  have h := root_sq w
  have hr := congrArg re h
  have hi := congrArg im h
  rw [rotated, sq, mul_re] at hr
  simp only [sq, mul_im, neg_re, neg_im, re_ofNat, im_ofNat, I_re, I_im] at hi
  constructor
  · linarith
  · norm_num at hi
    linarith

/-- The modular time at the point w. The sign e selects the half-line. -/
def angle (e : ℝ) (w : ℂ) : ℂ := -(2*π*e : ℝ) * (root w / (root w + (1 + e * I)))

variable {e : ℝ} {w : ℂ}

private theorem denominator (e : ℝ) (w : ℂ) : 1 ≤ normSq (root w + (1 + e * I)) := by
  have h := root_re w
  rw [normSq_apply]
  simp
  nlinarith [mul_self_nonneg ((root w).im + e)]

private theorem denominator_ne (e : ℝ) (w : ℂ) : root w + (1 + e * I) ≠ 0 :=
  normSq_pos.mp (zero_lt_one.trans_le (denominator e w))

theorem angle_diff (e : ℝ) : DifferentiableOn ℂ (angle e) {w : ℂ | 0 < w.im} :=
  (root_diff.div (root_diff.add_const _) fun w _ => denominator_ne e w).const_mul _

theorem angle_cont (e : ℝ) : ContinuousOn (angle e) {w : ℂ | 0 ≤ w.im} :=
  continuousOn_const.mul
    (root_cont.div (root_cont.add continuousOn_const) fun w _ => denominator_ne e w)

theorem angle_im (he : e^2 = 1) (w : ℂ) : (angle e w).im =
    2*π*((root w).re - e*(root w).im) / normSq (root w + (1 + e * I)) := by
  have h := (zero_lt_one.trans_le (denominator e w)).ne'
  rw [angle, ← ofReal_neg, im_ofReal_mul, div_im]
  simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  field_simp
  linear_combination (root w).re * he

theorem angle_mem (he : e^2 = 1) (hw : 0 ≤ w.im) : angle e w ∈ strip := by
  have ha := root_re w
  obtain ⟨hq, -⟩ := root_square w
  have hd := denominator e w
  have hsq : (e*(root w).im)^2 ≤ (root w).re^2 := by
    rw [mul_pow, he, one_mul]
    linarith
  have hn := abs_le_of_sq_le_sq' hsq ha
  change 0 ≤ (angle e w).im ∧ (angle e w).im ≤ π
  rw [angle_im he]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (by linarith [hn.2])) (zero_le_one.trans hd)
  · rw [div_le_iff₀ (zero_lt_one.trans_le hd), mul_comm 2 π, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have hm : normSq (root w + (1 + e * I)) =
        ((root w).re+1)^2 + ((root w).im+e)^2 := by
      rw [normSq_apply]
      simp
      ring
    rw [hm]
    nlinarith [sq_nonneg ((root w).im + e)]

/-- The modular time is real on the half-line of sign -e. -/
theorem angle_real (he : e^2 = 1) {t : ℝ} (ht : e * t ≤ 0) : (angle e t).im = 0 := by
  obtain ⟨hq, hp⟩ := root_square t
  rw [ofReal_im, mul_zero] at hq
  rw [ofReal_re] at hp
  have ha := root_re t
  have hs : ((root t).re - e*(root t).im) * ((root t).re + e*(root t).im) = 0 := by
    linear_combination hq - (root t).im^2 * he
  rw [angle_im he]
  rcases mul_eq_zero.mp hs with h | h
  · rw [h, mul_zero, zero_div]
  · have h₁ : (root t).re = -(e*(root t).im) := by linarith
    have h₂ : (root t).re * (e*(root t).im) = -(e*t) := by linear_combination e * hp
    have h₃ : (root t).re = 0 := by nlinarith
    have h₄ : e*(root t).im = 0 := by linarith
    rw [h₃, h₄, sub_zero, mul_zero, zero_div]

/-- Linear growth of the modular time on a bounded window. -/
theorem angle_lower (he : e^2 = 1) (hw : 0 ≤ w.im) (hn : ‖w‖ ≤ 3) : w.im / 20 ≤ (angle e w).im := by
  have ha := root_re w
  obtain ⟨hq, -⟩ := root_square w
  have hr : ‖root w‖^2 ≤ 6 := by
    rw [← norm_pow, root_sq, norm_mul, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
    linarith
  have hsum : (root w).re^2 + (root w).im^2 ≤ 6 := by
    rw [Complex.sq_norm, normSq_apply] at hr
    linarith
  have hre : (root w).re ≤ 5/2 := by nlinarith [sq_nonneg (root w).im]
  have hsq : (e*(root w).im)^2 ≤ (root w).re^2 := by
    rw [mul_pow, he, one_mul]
    linarith
  have hb := abs_le_of_sq_le_sq' hsq ha
  have hd := denominator e w
  have hm : normSq (root w + (1 + e * I)) ≤ 16 := by
    have h : normSq (root w + (1 + e * I)) =
        (root w).re^2+(root w).im^2 + 2*((root w).re+e*(root w).im) + 2 := by
      rw [normSq_apply]
      simp
      linear_combination he
    rw [h]
    nlinarith [hb.2, sq_nonneg ((root w).re - e*(root w).im)]
  have hg : 2 * w.im ≤ 5 * ((root w).re - e*(root w).im) := by
    have h : 2 * w.im = ((root w).re - e*(root w).im) * ((root w).re + e*(root w).im) := by
      linear_combination -hq + (root w).im^2 * he
    rw [h, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hb.2]) (by linarith [hb.2])
  rw [angle_im he, le_div_iff₀ (zero_lt_one.trans_le hd)]
  have h₁ : w.im / 20 * normSq (root w + (1 + e * I)) ≤ w.im / 20 * 16 :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have h₂ : 0 ≤ (root w).re - e*(root w).im := by linarith [hb.2]
  have h₃ := mul_le_mul_of_nonneg_right Real.two_le_pi h₂
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite
end
