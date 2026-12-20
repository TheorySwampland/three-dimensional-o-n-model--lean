module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Domination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! The discrete and continuum Fourier windows have the same integral
asymptotics against the moving spectral densities. The inverse-square
density bound holds simultaneously at all scales in the given sequence
outside one null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter MeasureTheory QFTInfra.Foundation Critical
open scoped Topology

variable {G : Site → ℝ} {w : Point 2 → ℝ} {A : ℝ → ℝ}

private theorem norm_density_window_le {a C : ℝ} {q : Point 2} (hb : ‖a‖ ≤ C / ‖q‖^2)
    (f : RealTest) :
    ‖a * ‖windowTransform f q‖^2‖ ≤ C * (‖q‖⁻¹ ^ 2 * ‖windowTransform f q‖^2) := by
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),inv_pow,← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem integrable_density_window {u : Point 2 → ℝ} {C : ℝ}
    (h : AEStronglyMeasurable u volume) (hb : ∀ᵐ q ∂volume, ‖u q‖ ≤ C / ‖q‖^2)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Integrable (fun q => u q * ‖windowTransform f q‖^2) := by
  refine ((integrable_window_inverse_square f hf).const_mul C).mono'
    (h.mul ((continuous_windowTransform f).norm.pow 2).aestronglyMeasurable) ?_
  exact hb.mono fun _ hq => norm_density_window_le hq f

theorem integrable_scaledDensity (h : Integrable w) (R : Scale) :
    Integrable (scaledDensity w R) :=
  (h.comp_smul (inv_ne_zero R.property.ne')).const_mul _

theorem tendsto_transform_difference (h : Spectrum G w) (ha : AxialProfile w A)
    (hs : ∀ p ∉ frequencyCell, w p = 0) {R : ℕ → Scale} (hR : Tendsto R atTop atTop)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun n =>
      (∫ q, scaledDensity w (R n) q * ‖sampledTransform (spacing (R n)) f q‖^2) -
      (∫ q, scaledDensity w (R n) q * ‖windowTransform f q‖^2)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := exists_scaledDensity_bound ha hs
  obtain ⟨g,hg,hg'⟩ := exists_scaled_domination h ha hs hR f hf
  have hb (n : ℕ) : ∀ᵐ q ∂volume, ‖scaledDensity w (R n) q‖ ≤ C / ‖q‖^2 := by
    filter_upwards [scaledDensity_nonneg h.nonneg (R n),hC (R n)] with q hq hle
    rwa [Real.norm_of_nonneg hq]
  let U (n : ℕ) (q : Point 2) :=
    scaledDensity w (R n) q * ‖sampledTransform (spacing (R n)) f q‖^2
  let V (n : ℕ) (q : Point 2) := scaledDensity w (R n) q * ‖windowTransform f q‖^2
  have hU (n) : Integrable (U n) := h.integrable_scaled (R n) f hf
  have hV (n) : Integrable (V n) := integrable_density_window
    (integrable_scaledDensity h.integrable (R n)).aestronglyMeasurable (hb n) f hf
  have ht : Tendsto (fun n => ∫ q, U n q - V n q) atTop (𝓝 (∫ _ : Point 2, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => g q + C * (‖q‖⁻¹ ^ 2 * ‖windowTransform f q‖^2))
      (.of_forall fun n => ((hU n).sub (hV n)).aestronglyMeasurable) ?_
      (hg.add ((integrable_window_inverse_square f hf).const_mul C)) ?_
    · filter_upwards [hg'] with n hn
      filter_upwards [hn,hb n] with q hq hq'
      exact (norm_sub_le _ _).trans (add_le_add hq (norm_density_window_le hq' f))
    · filter_upwards [ae_all_iff.mpr hb] with q hq
      simp only [U,V,← mul_sub]
      apply isBoundedUnder_le_mul_tendsto_zero
      · exact isBoundedUnder_of_eventually_le (a := C / ‖q‖^2) (Eventually.of_forall hq)
      · have he := ((tendsto_sampledTransform (vanishing_spacing hR) f q).norm.pow 2).sub_const
          (‖windowTransform f q‖^2)
        rw [sub_self] at he
        exact he
  simp only [integral_sub (hU _) (hV _),integral_zero] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
