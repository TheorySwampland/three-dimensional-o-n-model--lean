module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.ScaledOrder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.WeakDensity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.WeakOrder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.ProbeProfile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardLimit

/-! Along a field limit the rescaled spectra have a common weak subsequence
for every test window. Its Lebesgue density satisfies the sharp inverse-square
comparisons with the same coefficient along all field subsequences. -/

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

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {b : SpinSpace N} {w u : Point 2 → ℝ} {A : ℝ → ℝ} {R : ℕ → Scale} {a : ℝ}

structure ContinuumSpectrum (μ : FieldLaw N) (b : SpinSpace N) (a : ℝ) (u : Point 2 → ℝ) : Prop where
  nonnegative : 0 ≤ a
  measurable : AEStronglyMeasurable u volume
  bound : ∀ᵐ q ∂volume, a / oneNorm q ^ 2 ≤ u q ∧ u q ≤ a / ‖q‖ ^ 2
  variance : ∀ f : RealTest, HasCompactSupport (⇑f) →
    (∫ ω, (ω (directionTest b f))^2 ∂μ.toMeasure) = ∫ q, u q * ‖windowTransform f q‖^2

theorem ContinuumSpectrum.nonneg (h : ContinuumSpectrum μ b a u) : 0 ≤ᵐ[volume] u := by
  filter_upwards [h.bound] with q hq
  exact (div_nonneg h.nonnegative (sq_nonneg _)).trans hq.1

theorem ContinuumSpectrum.integrable (h : ContinuumSpectrum μ b a u)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Integrable (fun q => u q * ‖windowTransform f q‖^2) := by
  refine integrable_density_window (C := a) h.measurable ?_ f hf
  filter_upwards [h.nonneg,h.bound] with q hn hq
  rw [Real.norm_of_nonneg hn]
  exact hq.2

theorem exists_weak_spectrum {G : Site → ℝ} (h : Spectrum G w) (ha : SharpProfile w A)
    (hR : Tendsto R atTop atTop) :
    ∃ (k : ℕ → ℕ) (u : Point 2 → ℝ), StrictMono k ∧ AEStronglyMeasurable u volume ∧
      (∀ᵐ q ∂volume, axialLimit A / oneNorm q ^ 2 ≤ u q ∧ u q ≤ axialLimit A / ‖q‖^2) ∧
      ∀ f : RealTest, HasCompactSupport (⇑f) →
        Tendsto (fun j => ∫ q, scaledDensity w (R (k j)) q * ‖windowTransform f q‖^2)
          atTop (𝓝 (∫ q, u q * ‖windowTransform f q‖^2)) := by
  obtain ⟨C,_,hc⟩ := exists_scaledDensity_bound ha.axial ha.supported
  have hm (n : ℕ) := h.weighted_measurable (R n)
  have hb (n : ℕ) := weighted_bound (scaledDensity_nonneg h.nonneg (R n)) (hc (R n))
  obtain ⟨k,u,hk,hu,hw⟩ := exists_weak_density C hm hb
  refine ⟨k,unweight u,hk,(hu.aestronglyMeasurable.mono_ac volume_ac_weightVolume).div₀
    (continuous_norm.pow 2).aestronglyMeasurable,?_,?_⟩
  · have ht := hR.comp hk.tendsto_atTop
    have hl := ae_le_of_weak_limit (fun j => hm (k j)) (fun j => hb (k j)) hu hw
      (integrable_lowerLimit (axialLimit_nonneg ha.axial)) (ha.lower_limit ht) (ha.lower_le ht)
    have hh := ae_ge_of_weak_limit (fun j => hm (k j)) (fun j => hb (k j)) hu hw
      (integrable_const (axialLimit A)) (ha.upper_limit ht) (ha.le_upper ht)
    filter_upwards [volume_ac_weightVolume.ae_le hl,volume_ac_weightVolume.ae_le hh,
      ae_frequency_pos] with q hq hq' hp
    exact ⟨(le_div_iff₀ (by positivity : 0 < ‖q‖^2)).mpr hq,
      div_le_div_of_nonneg_right hq' (sq_nonneg _)⟩
  · intro f hf
    simpa only [integral_weighted_mul,integral_weightedWindow] using hw _ (memLp_weightedWindow f hf)

theorem exists_continuumSpectrum (ht : IsTranslationInvariant ν)
    (h : Spectrum (corr ν (probe ν b)) w) (ha : SharpProfile w A)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    ∃ u, ContinuumSpectrum μ b (axialLimit A) u := by
  obtain ⟨k,u,hk,hm,hb,hw⟩ := exists_weak_spectrum h ha hR
  refine ⟨u,axialLimit_nonneg ha.axial,hm,hb,fun f hf => ?_⟩
  have hd := tendsto_transform_difference h ha.axial ha.supported (hR.comp hk.tendsto_atTop) f hf
  have hs := hd.add (hw f hf)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at hs
  exact tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_fluctuation_sq hl (directionTest b f)).comp hk.tendsto_atTop) hs
    (Eventually.of_forall fun j => integral_fluctuation_eq ht h (R (k j)) f hf)

theorem exists_common_bound (hr : IsReflectionPositiveState ν.toMeasure) (b : SpinSpace N) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {R : ℕ → Scale} {μ : FieldLaw N}, Tendsto R atTop atTop →
      HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ →
      ∃ u, ContinuumSpectrum μ b a u := by
  obtain ⟨w,A,h,ha⟩ := exists_spectrum_probe hr b
  exact ⟨_,axialLimit_nonneg ha.axial,fun hR hl => exists_continuumSpectrum hr.stationary h ha hR hl⟩

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
