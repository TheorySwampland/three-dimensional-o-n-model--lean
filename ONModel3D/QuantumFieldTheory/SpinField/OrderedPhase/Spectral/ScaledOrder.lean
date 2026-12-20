module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.AxisLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.SharpProfile

/-! At almost every frequency the two comparisons hold eventually along
the given sequence. The exceptional set can be united over the countably
many scales. The additive alias error vanishes after multiplication by R⁻². -/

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

variable {w : Point 2 → ℝ} {A : ℝ → ℝ} {R : ℕ → Scale}

def upperComparison (A : ℝ → ℝ) (r : Scale) (q : Point 2) : ℝ :=
  r.val⁻¹^2 * A (r.val⁻¹ * ‖q‖) * ‖q‖^2

def lowerComparison (A : ℝ → ℝ) (r : Scale) (q : Point 2) : ℝ :=
  r.val⁻¹^2 * (A (r.val⁻¹ * oneNorm q) - 2 * A 1) * ‖q‖^2

def lowerLimit (a : ℝ) (q : Point 2) : ℝ :=
  a / oneNorm q ^ 2 * ‖q‖^2

theorem integrable_lowerLimit {a : ℝ} (ha : 0 ≤ a) :
    Integrable (lowerLimit a) weightVolume := by
  refine Integrable.of_bound ?_ a ?_
  · have hm := continuous_oneNorm.measurable
    unfold lowerLimit
    fun_prop
  apply weightVolume_ac.ae_le
  filter_upwards [ae_frequency_pos] with q hq
  have hp := hq.trans_le (norm_le_oneNorm q)
  rw [lowerLimit,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le (norm_le_oneNorm q) _) ha)

theorem SharpProfile.upper_limit (h : SharpProfile w A) (hR : Tendsto R atTop atTop) :
    ∀ᵐ q ∂weightVolume, Tendsto (fun n => upperComparison A (R n) q) atTop (𝓝 (axialLimit A)) := by
  apply weightVolume_ac.ae_le
  filter_upwards [ae_frequency_pos] with q hq
  have he := (tendsto_scaled_profile h.axial hR hq).mul_const (‖q‖^2)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hq.ne')] at he

theorem SharpProfile.lower_limit (h : SharpProfile w A) (hR : Tendsto R atTop atTop) :
    ∀ᵐ q ∂weightVolume, Tendsto (fun n => lowerComparison A (R n) q) atTop
      (𝓝 (lowerLimit (axialLimit A) q)) := by
  apply weightVolume_ac.ae_le
  filter_upwards [ae_frequency_pos] with q hq
  have hv : Tendsto (fun n => (R n).val⁻¹) atTop (𝓝 0) := vanishing_spacing hR
  have ht := tendsto_scaled_profile h.axial hR (hq.trans_le (norm_le_oneNorm q))
  simpa only [lowerComparison,lowerLimit,mul_sub,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero]
    using (ht.sub ((hv.pow 2).mul_const (2 * A 1))).mul_const (‖q‖^2)

theorem SharpProfile.le_upper (h : SharpProfile w A) (hR : Tendsto R atTop atTop) :
    ∀ᵐ q ∂weightVolume, ∀ᶠ n in atTop,
      weighted (scaledDensity w (R n)) q ≤ upperComparison A (R n) q := by
  have hv : Tendsto (fun n => (R n).val⁻¹) atTop (𝓝 0) := vanishing_spacing hR
  apply weightVolume_ac.ae_le
  filter_upwards [ae_frequency_pos, ae_all_iff.mpr fun n =>
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Point 2))
      (inv_ne_zero (R n).property.ne')).ae h.axial.upper] with q hq hu
  have ht : Tendsto (fun n => (R n).val⁻¹ * ‖q‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hv.mul_const ‖q‖
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hn
  have hp := inv_pos.mpr (R n).property
  have hh := hu n
  rw [norm_smul, Real.norm_of_nonneg hp.le, min_eq_right hn] at hh
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh (mul_pos hp hq))
    (sq_nonneg _)) (sq_nonneg _)

theorem SharpProfile.lower_le (h : SharpProfile w A) (hR : Tendsto R atTop atTop) :
    ∀ᵐ q ∂weightVolume, ∀ᶠ n in atTop,
      lowerComparison A (R n) q ≤ weighted (scaledDensity w (R n)) q := by
  have hv : Tendsto (fun n => (R n).val⁻¹) atTop (𝓝 0) := vanishing_spacing hR
  apply weightVolume_ac.ae_le
  filter_upwards [ae_all_iff.mpr fun n =>
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Point 2))
      (inv_ne_zero (R n).property.ne')).ae h.lower] with q hl
  have ht : Tendsto (fun n => (R n).val⁻¹ * oneNorm q) atTop (𝓝 0) := by
    simpa only [zero_mul] using hv.mul_const (oneNorm q)
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hn
  have hh := hl n
  rw [oneNorm_smul (inv_pos.mpr (R n).property).le] at hh
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh hn)
    (sq_nonneg _)) (sq_nonneg _)

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
