module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real-axis bound in prism/sampling.md, lines 72–82. Split at
the unit phase. On the right, differentiate the damped cosine times
the density, retaining the factor x to avoid division at the boundary. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Real Filter Set
open scoped Topology

private def wave (x : ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  (sin (x * exp (t/2)) : ℂ) * w t

private def damped (x t : ℝ) : ℝ :=
  exp ((-1/2) * t) * cos (x * exp (t/2))

variable {w : ℝ → ℂ} {C : ℝ}

private theorem integrable_wave (hw : ContDiff ℝ 1 w) (hi : Integrable w) (x : ℝ) :
    Integrable (wave x w) := by
  have hc : Continuous (wave x w) := by
    have := hw.continuous
    unfold wave
    fun_prop
  refine hi.norm.mono' hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [wave, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

private theorem left_wave (h₀ : ∀ t, ‖w t‖ ≤ C) (x a : ℝ) :
    ‖∫ t in Iic a, wave x w t‖ ≤ 2 * C * (|x| * exp ((1/2) * a)) := by
  have hi := (integrableOn_exp_mul_Iic (show (0:ℝ) < 1/2 by norm_num) a).const_mul (|x| * C)
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun t => ?_)).trans_eq ?_
  · rw [wave, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul abs_sin_le_abs (h₀ t) (norm_nonneg _) (abs_nonneg _)).trans_eq ?_
    rw [abs_mul, abs_of_pos (exp_pos _), show t/2 = 1/2 * t by ring]
    ring
  · rw [integral_const_mul, integral_exp_mul_Iic (by norm_num)]
    ring

private theorem damped_deriv (x t : ℝ) :
    HasDerivAt (damped x) (-(x * sin (x * exp (t/2)) + damped x t) / 2) t := by
  have hl := ((hasDerivAt_id' t).const_mul (-1/2 : ℝ)).exp
  have hr := (((hasDerivAt_id' t).div_const 2).exp.const_mul x).cos
  convert! hl.mul hr using 1
  unfold damped
  have he : exp ((-1/2) * t) * exp (t/2) = 1 := by
    rw [← exp_add, show -1/2*t + t/2 = 0 by ring, exp_zero]
  linear_combination (x * sin (x * exp (t/2)) / 2) * he

private theorem damped_le (x t : ℝ) : ‖(damped x t : ℂ)‖ ≤ exp ((-1/2) * t) := by
  rw [Complex.norm_real, Real.norm_eq_abs, damped, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

private theorem right_wave (hw : ContDiff ℝ 1 w) (hi : Integrable w)
    (h₀ : ∀ t, ‖w t‖ ≤ C) (h₁ : ∀ t, ‖deriv w t‖ ≤ C) (x a : ℝ) :
    |x| * ‖∫ t in Ioi a, wave x w t‖ ≤ 8 * C * exp ((-1/2) * a) := by
  let F (t : ℝ) : ℂ := (damped x t : ℂ) * (-2 * w t)
  let R (t : ℝ) : ℂ := (damped x t : ℂ) * (w t - 2 * deriv w t)
  have hd (t : ℝ) : HasDerivAt F ((x : ℂ) * wave x w t + R t) t := by
    have h := (hw.differentiable one_ne_zero t).hasDerivAt
    convert! (damped_deriv x t).ofReal_comp.mul (h.const_mul (-2 : ℂ)) using 1
    unfold R wave
    push_cast
    ring
  have hF (t : ℝ) : ‖F t‖ ≤ exp ((-1/2)*t) * (2*C) := by
    unfold F
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    exact mul_le_mul (damped_le x t) (mul_le_mul_of_nonneg_left (h₀ t) zero_le_two)
      (by positivity) (exp_pos _).le
  have hl : Tendsto F atTop (𝓝 0) := by
    apply squeeze_zero_norm hF
    have ht : Tendsto (fun t : ℝ => exp ((-1/2)*t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
    simpa using ht.mul_const (2*C)
  have hc : Continuous R := by
    have := hw.continuous_deriv_one
    have := hw.continuous
    unfold R damped
    fun_prop
  have hR (t : ℝ) : ‖R t‖ ≤ exp ((-1/2)*t) * (3*C) := by
    unfold R
    rw [norm_mul]
    refine mul_le_mul (damped_le x t) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (exp_pos _).le
    rw [norm_mul, Complex.norm_ofNat]
    linarith only [h₀ t, h₁ t]
  have hg := (integrableOn_exp_mul_Ioi (show (-1/2 : ℝ) < 0 by norm_num) a).mul_const (3*C)
  have hri : IntegrableOn R (Ioi a) := hg.mono' hc.aestronglyMeasurable (ae_of_all _ hR)
  have hni : ‖∫ t in Ioi a, R t‖ ≤ 6 * C * exp ((-1/2)*a) := by
    refine (norm_integral_le_of_norm_le hg (ae_of_all _ hR)).trans_eq ?_
    rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num)]
    ring
  have hwi := (integrable_wave hw hi x).integrableOn (s := Ioi a) |>.const_mul (x : ℂ)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) (hwi.add hri) hl
  rw [integral_add hwi hri, integral_const_mul, zero_sub] at he
  have hle := norm_sub_le (-F a) (∫ t in Ioi a, R t)
  rw [← eq_sub_of_add_eq he, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at hle
  linarith only [hle, hF a, hni]

theorem norm_integral_sin_exp_Ioi_le (hw : ContDiff ℝ 1 w) (hi : Integrable w)
    (h₀ : ∀ t, ‖w t‖ ≤ C) (h₁ : ∀ t, ‖deriv w t‖ ≤ C) (x a : ℝ) :
    |x| * ‖∫ t in Ioi a, (Real.sin (x * Real.exp (t/2)) : ℂ) * w t‖ ≤
      8 * C * Real.exp ((-1/2) * a) :=
  right_wave hw hi h₀ h₁ x a

theorem norm_integral_sin_exp_le (hw : ContDiff ℝ 1 w) (hi : Integrable w)
    (h₀ : ∀ t, ‖w t‖ ≤ C) (h₁ : ∀ t, ‖deriv w t‖ ≤ C) (x : ℝ) :
    ‖∫ t : ℝ, (Real.sin (x * Real.exp (t/2)) : ℂ) * w t‖ ≤ 12 * C := by
  have hC := (norm_nonneg _).trans (h₀ 0)
  by_cases hx : x = 0
  · subst x
    simpa using mul_nonneg (show (0:ℝ) ≤ 12 by norm_num) hC
  let a := -2 * log |x|
  have hx' := abs_pos.mpr hx
  have ha : exp ((-1/2) * a) = |x| := by
    rw [show (-1/2) * a = log |x| by unfold a; ring, exp_log hx']
  have hb : |x| * exp ((1/2) * a) = 1 := by
    rw [← ha, ← exp_add, show (-1/2)*a + 1/2*a = 0 by ring, exp_zero]
  have hL := left_wave h₀ x a
  rw [hb, mul_one] at hL
  have hR := right_wave hw hi h₀ h₁ x a
  rw [ha, mul_comm (8*C)] at hR
  change ‖∫ t : ℝ, wave x w t‖ ≤ 12 * C
  rw [← integral_add_compl measurableSet_Iic (integrable_wave hw hi x) (s := Iic a), compl_Iic]
  refine (norm_add_le _ _).trans ?_
  linarith only [hL, (le_of_mul_le_mul_left hR hx'), hC]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
