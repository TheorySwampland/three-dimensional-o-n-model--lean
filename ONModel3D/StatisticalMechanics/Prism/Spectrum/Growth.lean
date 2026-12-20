module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Energy
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Complexify
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Power
import Mathlib.Tactic.Ring

/-! The spectral moment bound for the complexified insertion,
ising-ii/prism/layer.md, lines 43–59 and sampling.md, lines 18–30. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open MeasureTheory

variable (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ]

private theorem energy_le_of_le_cpow {z : ℂ} (hz : 0 < z.re) {f : E}
    (hf : ∀ t, |f t| ≤ ‖cpow z t‖) :
    energy μ f ≤ ∫ t, t.val ^ (1 + 2 * z.re) ∂μ := by
  calc
    _ ≤ ∫ t, t.val * ‖cpow z t‖ ^ 2 ∂μ := by
      have hi : Integrable (fun t => t.val * ‖cpow z t‖ ^ 2) μ :=
        (continuous_subtypeVal.mul ((cpow z).continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      refine integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg t.property.1 (sq_nonneg _))
        hi (ae_of_all _ fun t => mul_le_mul_of_nonneg_left ?_ t.property.1)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf t) 2
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [cpow_apply hz, Complex.norm_cpow_eq_rpow_re_of_nonneg t.property.1 hz.ne',
        two_mul, Real.rpow_add_of_nonneg t.property.1 zero_le_one (add_nonneg hz.le hz.le),
        Real.rpow_one, Real.rpow_add_of_nonneg t.property.1 hz.le hz.le, sq]

theorem norm_complexify_cpow_le {D : E →L[ℝ] E →L[ℝ] ℝ} {K : ℝ} {z w : ℂ}
    (hK : 0 ≤ K)
    (hD : ∀ f g, ‖D f g‖ ≤ K * Real.sqrt (energy μ f) * Real.sqrt (energy μ g))
    (hz : 0 < z.re) (hw : 0 < w.re) :
    ‖complexify D (cpow z) (cpow w)‖ ≤
      4 * K * Real.sqrt (∫ t, t.val ^ (1 + 2 * z.re) ∂μ) *
        Real.sqrt (∫ t, t.val ^ (1 + 2 * w.re) ∂μ) := by
  let A (u : ℂ) := Real.sqrt (∫ t, t.val ^ (1 + 2 * u.re) ∂μ)
  have h (f g : E) (hf : ∀ t, |f t| ≤ ‖cpow z t‖) (hg : ∀ t, |g t| ≤ ‖cpow w t‖) :
      ‖D f g‖ ≤ K * A z * A w :=
    (hD f g).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_le_of_le_cpow μ hz hf)) hK)
      (Real.sqrt_le_sqrt (energy_le_of_le_cpow μ hw hg))
      (Real.sqrt_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _)))
  have hr (u : ℂ) (t : Set.Icc (0 : ℝ) 1) : |realPart (cpow u) t| ≤ ‖cpow u t‖ :=
    Complex.abs_re_le_norm _
  have hi (u : ℂ) (t : Set.Icc (0 : ℝ) 1) : |imagPart (cpow u) t| ≤ ‖cpow u t‖ :=
    Complex.abs_im_le_norm _
  rw [complexify_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
  refine (add_le_add (norm_sub_le _ _) (norm_add_le _ _)).trans ?_
  refine (add_le_add (add_le_add (h _ _ (hr z) (hr w)) (h _ _ (hi z) (hi w)))
    (add_le_add (h _ _ (hr z) (hi w)) (h _ _ (hi z) (hr w)))).trans_eq ?_
  unfold A
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
