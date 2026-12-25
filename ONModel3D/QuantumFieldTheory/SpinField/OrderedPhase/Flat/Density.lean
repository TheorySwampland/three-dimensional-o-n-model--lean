module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.SecondDifference
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.WeakDensity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.WeakOrder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Weight
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak limits of frequency densities without decay, for the flat limits of
large-charge/exponent.md. The densities are bounded by a constant multiple of
(1 + ‖q‖⁻¹)². Second order decay of both transforms compensates the missing
inverse square at high frequency and gives the integrable majorant of the
massless case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation Critical Spectral
open scoped Topology

variable {v l u : Point 2 → ℝ} {K M C : ℝ} {R : ℕ → Scale}

/-- The bound shared by the densities and their profiles. -/
structure Controlled (K : ℝ) (v : Point 2 → ℝ) : Prop where
  measurable : AEStronglyMeasurable v volume
  bound : ∀ᵐ q ∂(volume : Measure (Point 2)), ‖v q‖ ≤ K * (1 + ‖q‖⁻¹) ^ 2

theorem norm_mul_sq_le {a z : ℝ} {q : Point 2} (hq : 0 < ‖q‖)
    (ha : ‖a‖ ≤ K * (1 + ‖q‖⁻¹) ^ 2) (hz : 0 ≤ z) (hb : z ≤ C / (1 + ‖q‖) ^ 2) :
    ‖a * z ^ 2‖ ≤ K * C ^ 2 * (‖q‖⁻¹ ^ 2 * (1 + ‖q‖)⁻¹ ^ 2) := by
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg z)]
  refine (mul_le_mul ha (pow_le_pow_left₀ hz hb 2) (sq_nonneg z)
    ((norm_nonneg a).trans ha)).trans_eq ?_
  field_simp
  ring

theorem Controlled.integrable (h : Controlled K v) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Integrable (fun q => v q * ‖windowTransform f q‖ ^ 2) := by
  obtain ⟨C, _, _, hc⟩ := exists_windowTransform_decay_sq f hf
  refine (integrable_majorant.const_mul (K * C ^ 2)).mono'
    (h.measurable.mul ((continuous_windowTransform f).norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_frequency_pos, h.bound] with q hq hb
  exact norm_mul_sq_le hq hb (norm_nonneg _) (hc q)

/-- The sampled and the continuum transform have the same asymptotic
integrals against any uniformly controlled densities of the moving cells. -/
theorem tendsto_controlled_difference {v : ℕ → Point 2 → ℝ} (h : ∀ k, Controlled K (v k))
    (hs : ∀ k q, (R k).val⁻¹ • q ∉ frequencyCell → v k q = 0) (hR : Tendsto R atTop atTop)
    (f : RealTest) (hf : HasCompactSupport (⇑f))
    (hi : ∀ k, Integrable fun q => v k q * ‖sampledTransform (spacing (R k)) f q‖ ^ 2) :
    Tendsto (fun k => (∫ q, v k q * ‖sampledTransform (spacing (R k)) f q‖ ^ 2) -
      ∫ q, v k q * ‖windowTransform f q‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, _, hd, hc⟩ := exists_windowTransform_decay_sq f hf
  have hv : Tendsto (fun k => (spacing (R k)).val) atTop (𝓝 0) := vanishing_spacing hR
  have hw (k) := (h k).integrable f hf
  have hb := ae_all_iff.mpr fun k => (h k).bound
  have ht : Tendsto (fun k => ∫ q, (v k q * ‖sampledTransform (spacing (R k)) f q‖ ^ 2 -
      v k q * ‖windowTransform f q‖ ^ 2)) atTop (𝓝 (∫ _ : Point 2, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => 2 * (K * C ^ 2 * (‖q‖⁻¹ ^ 2 * (1 + ‖q‖)⁻¹ ^ 2)))
      (.of_forall fun k => ((hi k).sub (hw k)).aestronglyMeasurable) ?_
      ((integrable_majorant.const_mul _).const_mul 2) ?_
    · filter_upwards [hv.eventually (ge_mem_nhds one_pos)] with k hk
      filter_upwards [ae_frequency_pos, hb] with q hq hle
      by_cases hz : (R k).val⁻¹ • q ∈ frequencyCell
      · refine (norm_sub_le _ _).trans ?_
        rw [two_mul]
        exact add_le_add
          (norm_mul_sq_le hq (hle k) (norm_nonneg _) (hd _ hk q hz))
          (norm_mul_sq_le hq (hle k) (norm_nonneg _) (hc q))
      · have hn := (norm_nonneg _).trans
          (norm_mul_sq_le hq (hle k) (norm_nonneg _) (hc q))
        rw [hs k q hz, zero_mul, zero_mul, sub_zero, norm_zero]
        exact mul_nonneg zero_le_two hn
    · filter_upwards [hb] with q hq
      simp only [← mul_sub]
      apply isBoundedUnder_le_mul_tendsto_zero
      · exact isBoundedUnder_of_eventually_le (Eventually.of_forall hq)
      · have he := ((tendsto_sampledTransform (vanishing_spacing hR) f q).norm.pow 2).sub_const
          (‖windowTransform f q‖ ^ 2)
        rwa [sub_self] at he
  simp only [integral_sub (hi _) (hw _), integral_zero] at ht
  exact ht

/-- Bounded representative on the finite reference measure of the massless case. -/
def tempered (v : Point 2 → ℝ) (q : Point 2) : ℝ := weighted v q * (1 + ‖q‖)⁻¹ ^ 2

def temperedWindow (f : RealTest) (q : Point 2) : ℝ := (1 + ‖q‖) ^ 2 * weightedWindow f q

theorem integral_tempered (v : Point 2 → ℝ) (f : RealTest) :
    (∫ q, tempered v q * temperedWindow f q ∂weightVolume) =
      ∫ q, v q * ‖windowTransform f q‖ ^ 2 := by
  rw [← integral_weighted_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have hp : 0 < 1 + ‖q‖ := by positivity
  simp only [tempered, temperedWindow]
  field_simp

theorem memLp_temperedWindow (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    MemLp (temperedWindow f) 2 weightVolume := by
  obtain ⟨C, _, _, hc⟩ := exists_windowTransform_decay_sq f hf
  have hm : Continuous (temperedWindow f) :=
    ((continuous_const.add continuous_norm).pow 2).mul
      (((continuous_const.add continuous_norm).pow 2).mul
        ((continuous_windowTransform f).norm.pow 2))
  refine MemLp.of_bound hm.aestronglyMeasurable (C ^ 2) (.of_forall fun q => ?_)
  have he : temperedWindow f q = (‖windowTransform f q‖ * (1 + ‖q‖) ^ 2) ^ 2 := by
    simp only [temperedWindow, weightedWindow]
    ring
  rw [he, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp (hc q)) 2

theorem Controlled.tempered_measurable (h : Controlled K v) :
    AEStronglyMeasurable (tempered v) weightVolume := by
  have hm : Measurable fun q : Point 2 => (1 + ‖q‖)⁻¹ ^ 2 := by fun_prop
  exact ((h.measurable.mono_ac weightVolume_ac).mul
    (continuous_norm.pow 2).aestronglyMeasurable).mul hm.aestronglyMeasurable

theorem Controlled.tempered_bound (h : Controlled K v) :
    ∀ᵐ q ∂weightVolume, ‖tempered v q‖ ≤ K := by
  apply weightVolume_ac.ae_le
  filter_upwards [ae_frequency_pos, h.bound] with q hq hb
  rw [tempered, weighted, mul_assoc, norm_mul,
    Real.norm_of_nonneg (show 0 ≤ ‖q‖ ^ 2 * (1 + ‖q‖)⁻¹ ^ 2 by positivity)]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  field_simp
  ring

/-- A weak limit which keeps two one-sided pointwise comparisons. -/
theorem exists_controlled_limit {v L U : ℕ → Point 2 → ℝ} (h : ∀ k, Controlled K (v k))
    (hl : Controlled M l) (hu : Controlled M u)
    (hL : ∀ᵐ q ∂(volume : Measure (Point 2)), Tendsto (fun k => L k q) atTop (𝓝 (l q)))
    (hU : ∀ᵐ q ∂(volume : Measure (Point 2)), Tendsto (fun k => U k q) atTop (𝓝 (u q)))
    (hle : ∀ᵐ q ∂(volume : Measure (Point 2)), ∀ᶠ k in atTop, L k q ≤ v k q)
    (hge : ∀ᵐ q ∂(volume : Measure (Point 2)), ∀ᶠ k in atTop, v k q ≤ U k q) :
    ∃ (φ : ℕ → ℕ) (w : Point 2 → ℝ), StrictMono φ ∧ AEStronglyMeasurable w volume ∧
      (∀ᵐ q ∂(volume : Measure (Point 2)), l q ≤ w q ∧ w q ≤ u q) ∧
      ∀ f : RealTest, HasCompactSupport (⇑f) →
        Tendsto (fun j => ∫ q, v (φ j) q * ‖windowTransform f q‖ ^ 2) atTop
          (𝓝 (∫ q, w q * ‖windowTransform f q‖ ^ 2)) := by
  obtain ⟨φ, z, hφ, hz, hw⟩ := exists_weak_density K (fun k => (h k).tempered_measurable)
    fun k => (h k).tempered_bound
  let w (q : Point 2) := unweight z q * (1 + ‖q‖) ^ 2
  have he : ∀ᵐ q ∂(volume : Measure (Point 2)), tempered w q = z q := by
    filter_upwards [ae_frequency_pos] with q hq
    simp only [tempered, weighted, w, unweight]
    field_simp
  have hp (q : Point 2) : 0 ≤ ‖q‖ ^ 2 * (1 + ‖q‖)⁻¹ ^ 2 := by positivity
  have hle' := ae_le_of_weak_limit (l := fun j => tempered (L (φ j)))
    (fun j => (h (φ j)).tempered_measurable) (fun j => (h (φ j)).tempered_bound) hz hw
    (Integrable.of_bound hl.tempered_measurable M hl.tempered_bound)
    (weightVolume_ac.ae_le (hL.mono fun q hq =>
      ((hq.comp hφ.tendsto_atTop).mul_const _).mul_const _))
    (weightVolume_ac.ae_le (hle.mono fun q hq => (hφ.tendsto_atTop.eventually hq).mono
      fun j hj => by
        simpa only [tempered, weighted, mul_assoc] using mul_le_mul_of_nonneg_right hj (hp q)))
  have hge' := ae_ge_of_weak_limit (l := fun j => tempered (U (φ j)))
    (fun j => (h (φ j)).tempered_measurable) (fun j => (h (φ j)).tempered_bound) hz hw
    (Integrable.of_bound hu.tempered_measurable M hu.tempered_bound)
    (weightVolume_ac.ae_le (hU.mono fun q hq =>
      ((hq.comp hφ.tendsto_atTop).mul_const _).mul_const _))
    (weightVolume_ac.ae_le (hge.mono fun q hq => (hφ.tendsto_atTop.eventually hq).mono
      fun j hj => by
        simpa only [tempered, weighted, mul_assoc] using mul_le_mul_of_nonneg_right hj (hp q)))
  refine ⟨φ, w, hφ, ((hz.aestronglyMeasurable.mono_ac volume_ac_weightVolume).div₀
    (continuous_norm.pow 2).aestronglyMeasurable).mul
      ((continuous_const.add continuous_norm).pow 2).aestronglyMeasurable, ?_, fun f hf => ?_⟩
  · filter_upwards [volume_ac_weightVolume.ae_le hle', volume_ac_weightVolume.ae_le hge',
      ae_frequency_pos, he] with q h1 h2 hq h3
    have hq' : 0 < ‖q‖ ^ 2 * (1 + ‖q‖)⁻¹ ^ 2 := by positivity
    rw [← h3] at h1 h2
    simp only [tempered, weighted, mul_assoc] at h1 h2
    exact ⟨le_of_mul_le_mul_right h1 hq', le_of_mul_le_mul_right h2 hq'⟩
  · have ht := hw _ (memLp_temperedWindow f hf)
    simp only [integral_tempered] at ht
    have he' : tempered w =ᵐ[weightVolume] z := weightVolume_ac.ae_le he
    have hz' : (∫ q, tempered w q * temperedWindow f q ∂weightVolume) =
        ∫ q, z q * temperedWindow f q ∂weightVolume :=
      integral_congr_ae (he'.mul (.refl _ (temperedWindow f)))
    rwa [← hz', integral_tempered] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
