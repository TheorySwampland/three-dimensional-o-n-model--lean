module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Domination
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Heat representation of the inverse square multiplier. Its time
integral is computed away from the zero frequency. The same identity
for the norm provides the integrability required by Fubini. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory QFTInfra.Foundation Critical

private theorem norm_sq_le_frequency_sum (q : Point 2) :
    ‖q‖^2 ≤ ∑ i, (q i)^2 := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 q
  have h : ‖q‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le x)
  simpa [x, EuclideanSpace.norm_sq_eq] using pow_le_pow_left₀ (norm_nonneg _) h 2

theorem integrable_heat_frequency (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Integrable (fun q : Point 2 => (1 / (∑ i, (q i)^2)) * ‖windowTransform f q‖^2) := by
  refine (integrable_window_inverse_square f hf).mono' ?_ ?_
  · have hm := (continuous_windowTransform f).measurable
    fun_prop
  filter_upwards [ae_frequency_pos] with q hq
  rw [Real.norm_of_nonneg (by positivity), inv_pow, ← one_div]
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (pow_pos hq 2) (norm_sq_le_frequency_sum q)) (sq_nonneg _)

private theorem integral_heat_time {c : ℝ} (hc : 0 < c) (u : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * c) * u) = (1 / c) * u := by
  have he (t : ℝ) : -t * c = -c * t := by ring
  simp_rw [he]
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hc), mul_zero,
    Real.exp_zero, neg_div_neg_eq]

theorem integrable_heat_frequency_prod (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Integrable (Function.uncurry fun (q : Point 2) (t : ℝ) =>
      Real.exp (-t * (∑ i, (q i)^2)) * ‖windowTransform f q‖^2)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  refine (integrable_prod_iff ?_).mpr ⟨?_,?_⟩
  · have hm := (continuous_windowTransform f).measurable
    unfold Function.uncurry
    fun_prop
  · filter_upwards [ae_frequency_pos] with q hq
    have hp := (pow_pos hq 2).trans_le (norm_sq_le_frequency_sum q)
    have he (t : ℝ) : -t * (∑ i, (q i)^2) = -(∑ i, (q i)^2) * t := by ring
    simp only [Function.uncurry, he]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0).integrable.mul_const _
  · refine (integrable_heat_frequency f hf).congr ?_
    filter_upwards [ae_frequency_pos] with q hq
    have hp := (pow_pos hq 2).trans_le (norm_sq_le_frequency_sum q)
    simp only [Function.uncurry,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), integral_heat_time hp]

theorem integral_heat_frequency (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ q : Point 2, (1 / (∑ i, (q i)^2)) * ‖windowTransform f q‖^2) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ q : Point 2,
        Real.exp (-t * (∑ i, (q i)^2)) * ‖windowTransform f q‖^2 := by
  refine Eq.trans ?_ (integral_integral_swap (integrable_heat_frequency_prod f hf))
  apply integral_congr_ae
  filter_upwards [ae_frequency_pos] with q hq
  exact (integral_heat_time ((pow_pos hq 2).trans_le (norm_sq_le_frequency_sum q)) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
