module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Estimate
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Support
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Pairing
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Detect

/-! Support detection from the odd transforms, prism/sampling.md, lines
84–95. For each finite strip the density is integrable. Pairing before
passing to the limit reduces the spectral side to a compact interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology ContDiff

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C R M ε : ℝ} {a : ℕ → ℂ} {w : ℕ → ℝ → ℂ}
variable {v : ℝ → ℂ}

theorem continuous_wave {g : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g) :
    Continuous (wave g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖)
    (Eventually.of_forall fun y => (integrable_wave hc hi y).aestronglyMeasurable) ?_
    hi.norm ?_
  · filter_upwards with y
    filter_upwards with t
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  · filter_upwards with t
    exact (show Continuous fun y : ℝ => (Real.sin (y * Real.exp (t/2)):ℂ) * g t by
      fun_prop).tendsto x

namespace WaveBounds

variable (h : WaveBounds r B C M R w a)
include h

theorem integral_fourier_limit {g : ℝ → ℂ} (hc : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, wave (w n) x * fourier g x) atTop
      (𝓝 (∫ x : ℝ, oddSeries a x * fourier g x)) := by
  have hi := integrable_fourier_of_compact hc hs
  refine tendsto_integral_filter_of_dominated_convergence (fun x => 12*C * ‖fourier g x‖)
    ?_ ?_ (hi.norm.const_mul _) ?_
  · filter_upwards [h.regular] with n hn
    exact (continuous_wave hn.2.1.continuous hn.2.2.1).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  · filter_upwards [h.real_bound] with n hn
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hn x) (norm_nonneg _)
  · exact Eventually.of_forall fun x => (h.tendsto_wave x).mul tendsto_const_nhds

theorem zero_right (hv : Continuous v) (ht : ∀ t, Tendsto (fun n => w n t) atTop (𝓝 (v t)))
    (t : ℝ) (hx : R < Real.exp (t/2)) : v t = 0 := by
  refine zero_of_exp_tests h.radius hv ?_ t hx
  intro b hb g hc hs hg
  have hb' := h.radius.trans_lt hb
  have hz := integral_zero_of_type (le_max_of_le_left h.scale) h.radius hb
    h.differentiable h.exponential_type hc hs hg
  have hlim := h.integral_fourier_limit hc hs
  rw [hz] at hlim
  let G (s : ℝ) := g (Real.exp (s/2))
  have hG : Continuous G := hc.continuous.comp (continuous_id.div_const 2).rexp
  have hGi : Integrable G := hG.integrable_of_hasCompactSupport
    (compact_exp_half hb' hc.continuous hs hg)
  have he : Tendsto (fun n => ∫ s, G s * w n s) atTop (𝓝 (∫ s, G s * v s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖G s‖ * C)
      ?_ ?_ (hGi.norm.mul_const _) ?_
    · filter_upwards [h.regular] with n hn
      exact (hG.mul hn.2.1.continuous).aestronglyMeasurable
    · filter_upwards [h.regular] with n hn
      filter_upwards with s
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hn.2.2.2.1 s) (norm_nonneg _)
    · exact Eventually.of_forall fun s => tendsto_const_nhds.mul (ht s)
  have hn (s : ℝ) : g (-Real.exp (s/2)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h' => (not_le.mpr ((neg_lt_zero.mpr (Real.exp_pos _)).trans hb')) (hg h')
  have ht' := he.const_mul ((Real.pi:ℂ) / Complex.I)
  have hq : (Real.pi:ℂ) / Complex.I * ∫ s, G s * v s = 0 := by
    refine tendsto_nhds_unique ht' (hlim.congr' ?_)
    filter_upwards [h.regular] with n hw
    rw [integral_wave_fourier hw.2.2.1 hc hs]
    simp only [hn,sub_zero,G]
  exact (mul_eq_zero.mp hq).resolve_left
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)

end WaveBounds

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
