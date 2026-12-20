module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Translate

/-! Linearity and the uniform integral estimate for the smoothing test in
ising-ii/prism/sampling.md, lines 32–37 and 95–99. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Complex
open scoped ContDiff

variable {f : ℂ → ℂ} {C : ℝ} {g h : ℝ → ℂ}

theorem integrable_smooth_integrand (hc : Continuous (fun y : ℝ => f (y * I)))
    (hb : ∀ y : ℝ, ‖f (y * I)‖ ≤ C) (hg : ContDiff ℝ ∞ g) (sg : HasCompactSupport g)
    (t : ℝ) : Integrable (fun y : ℝ => exp (-((t : ℂ) * I) * (y : ℂ)) *
      (f (y * I) * laplace g (y * I))) := by
  have hi := (integrable_axis hg sg).bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)
  have he : Continuous (fun y : ℝ => exp (-((t : ℂ) * I) * (y : ℂ))) :=
    continuous_exp.comp (continuous_const.mul continuous_ofReal)
  exact hi.bdd_mul (c := 1) he.aestronglyMeasurable
    (ae_of_all _ fun y => by simp [norm_exp, mul_re])

theorem smooth_add (hc : Continuous (fun y : ℝ => f (y * I)))
    (hb : ∀ y : ℝ, ‖f (y * I)‖ ≤ C) (hg : ContDiff ℝ ∞ g) (sg : HasCompactSupport g)
    (hh : ContDiff ℝ ∞ h) (sh : HasCompactSupport h) (t : ℝ) :
    smooth f (g + h) t = smooth f g t + smooth f h t := by
  have ha (z : ℂ) : laplace (g + h) z = laplace g z + laplace h z := by
    simp only [laplace, Pi.add_apply, mul_add]
    exact integral_add (integrable_laplace_compact hg.continuous sg z)
      (integrable_laplace_compact hh.continuous sh z)
  simp only [smooth_apply, ha, mul_add]
  rw [integral_add (integrable_smooth_integrand hc hb hg sg t)
    (integrable_smooth_integrand hc hb hh sh t), add_div]

theorem smooth_smul_unconditional (f : ℂ → ℂ) (g : ℝ → ℂ) (c : ℂ) (t : ℝ) :
    smooth f (fun x => c * g x) t = c * smooth f g t := by
  have hs (z : ℂ) : laplace (fun x => c * g x) z = c * laplace g z := by
    unfold laplace
    simp_rw [mul_left_comm _ c, integral_const_mul]
  simp only [smooth_apply, hs]
  rw [← mul_div_assoc, ← integral_const_mul]
  apply congrArg (· / (2 * (Real.pi : ℂ)))
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [mul_left_comm (f _), mul_left_comm]

theorem smooth_smul (_hc : Continuous (fun y : ℝ => f (y * I)))
    (_hb : ∀ y : ℝ, ‖f (y * I)‖ ≤ C) (_hg : ContDiff ℝ ∞ g) (_sg : HasCompactSupport g)
    (c : ℂ) (t : ℝ) : smooth f (fun x => c * g x) t = c * smooth f g t :=
  smooth_smul_unconditional f g c t

theorem norm_smooth_le (hc : Continuous (fun y : ℝ => f (y * I)))
    (hb : ∀ y : ℝ, ‖f (y * I)‖ ≤ C) (hg : ContDiff ℝ ∞ g) (sg : HasCompactSupport g)
    (t : ℝ) :
    ‖smooth f g t‖ ≤ (C / ‖(2 : ℂ) * Real.pi‖) * ∫ y : ℝ, ‖laplace g (y * I)‖ := by
  let φ (y : ℝ) := f (y * I) * laplace g (y * I)
  have hi : Integrable φ :=
    (integrable_axis hg sg).bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)
  change ‖fourier φ t / (2 * (Real.pi : ℂ))‖ ≤ _
  rw [norm_div, div_mul_eq_mul_div, ← integral_const_mul]
  refine div_le_div_of_nonneg_right ((norm_fourier_le φ t).trans
    (integral_mono hi.norm ((integrable_axis hg sg).norm.const_mul C) ?_)) (norm_nonneg _)
  intro y
  dsimp only [φ]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
