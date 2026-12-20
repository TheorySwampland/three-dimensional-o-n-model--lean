module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Domination

/-! Use the integrable majorant as the reference measure for weak
compactness. Removing the inverse square from the spectrum gives a
bounded function. The matching Fourier window lies in the same L² space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Spectral

open Critical
open UnitAddTorus
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

def weightVolume : Measure (Point 2) :=
  volume.withDensity fun q => ENNReal.ofReal (‖q‖⁻¹ ^ 2 * (1 + ‖q‖)⁻¹ ^ 2)

instance finite_weightVolume : IsFiniteMeasure weightVolume :=
  isFiniteMeasure_withDensity integrable_majorant.lintegral_lt_top.ne

theorem weightVolume_ac : weightVolume ≪ volume := withDensity_absolutelyContinuous _ _

theorem volume_ac_weightVolume : volume ≪ weightVolume := by
  apply withDensity_absolutelyContinuous' (by fun_prop)
  filter_upwards [ae_frequency_pos] with q hq
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

def weighted (u : Point 2 → ℝ) (q : Point 2) : ℝ := u q * ‖q‖^2

def unweight (u : Point 2 → ℝ) (q : Point 2) : ℝ := u q / ‖q‖^2

def weightedWindow (f : RealTest) (q : Point 2) : ℝ :=
  (1 + ‖q‖)^2 * ‖windowTransform f q‖^2

theorem memLp_weightedWindow (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    MemLp (weightedWindow f) 2 weightVolume := by
  obtain ⟨C,_,hc⟩ := exists_windowTransform_decay f hf
  have hm : Continuous (weightedWindow f) :=
    (continuous_const.add continuous_norm |>.pow 2).mul ((continuous_windowTransform f).norm.pow 2)
  apply MemLp.of_bound hm.aestronglyMeasurable (C^2)
  filter_upwards with q
  rw [weightedWindow,Real.norm_of_nonneg (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (hc q)) 2

theorem integral_weightedWindow (u : Point 2 → ℝ) (f : RealTest) :
    (∫ q, u q * weightedWindow f q ∂weightVolume) =
      ∫ q, unweight u q * ‖windowTransform f q‖^2 := by
  rw [weightVolume,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with q
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,weightedWindow,unweight]
  have hp : 0 < 1 + ‖q‖ := by positivity
  rw [div_eq_mul_inv,inv_pow,inv_pow]
  field_simp

theorem integral_weighted_mul (u : Point 2 → ℝ) (f : RealTest) :
    (∫ q, weighted u q * weightedWindow f q ∂weightVolume) = ∫ q, u q * ‖windowTransform f q‖^2 := by
  rw [integral_weightedWindow]
  apply integral_congr_ae
  filter_upwards [ae_frequency_pos] with q hq
  rw [unweight,weighted,mul_div_cancel_right₀ _ (pow_ne_zero 2 hq.ne')]

variable {G : Site → ℝ} {w : Point 2 → ℝ}

theorem Spectrum.scaled_measurable (h : Spectrum G w) (R : Scale) :
    AEStronglyMeasurable (scaledDensity w R) volume :=
  (h.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero R.property.ne'))).const_mul _

theorem Spectrum.weighted_measurable (h : Spectrum G w) (R : Scale) :
    AEStronglyMeasurable (weighted (scaledDensity w R)) weightVolume :=
  ((h.scaled_measurable R).mono_ac weightVolume_ac).mul
    (continuous_norm.pow 2).aestronglyMeasurable

theorem weighted_bound {C : ℝ} {u : Point 2 → ℝ} (h : 0 ≤ᵐ[volume] u)
    (hb : ∀ᵐ q ∂volume, u q ≤ C / ‖q‖^2) :
    ∀ᵐ q ∂weightVolume, ‖weighted u q‖ ≤ C := by
  apply weightVolume_ac.ae_le
  filter_upwards [ae_frequency_pos,h,hb] with q hq hu hc
  rw [weighted,Real.norm_of_nonneg (mul_nonneg hu (sq_nonneg _))]
  exact (le_div_iff₀ (by positivity)).mp hc

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
