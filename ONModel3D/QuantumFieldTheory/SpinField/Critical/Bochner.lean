module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Periodogram
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The box construction of the lattice spectral probability. This
does not presuppose decay of the correlations or a spectral density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter UnitAddTorus StatisticalMechanics.PhaseDiagram
open scoped Topology ENNReal

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def torusApproximation (ht : IsTranslationInvariant ν) (n : ℕ) :
    ProbabilityMeasure FrequencyTorus := by
  let S := sampleBox (n+1)
  let f (p : FrequencyTorus) := (periodogram ν S p).re
  have hc : Continuous f := Complex.continuous_re.comp (continuous_periodogram ν S)
  have hm : (0:ℝ) < S.card := by unfold S; rw [sampleBox_card]; positivity
  refine ⟨(torusHaar (Fin 3)).withDensity (fun p => ENNReal.ofReal (f p / S.card)),?_⟩
  constructor
  have hi := hc.integrable_of_hasCompactSupport
    (μ := torusHaar (Fin 3)) (.of_compactSpace _)
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (Eventually.of_forall
      fun p => div_nonneg (periodogram_nonneg ht S p) hm.le),integral_div]
  unfold f
  rw [integral_periodogram ht,div_self hm.ne', ENNReal.ofReal_one]

theorem torusApproximation_mode (ht : IsTranslationInvariant ν) (n : ℕ) (z : Site) :
    (∫ p, mFourier z p ∂(torusApproximation ht n).toMeasure) =
      (↑(((overlapping (sampleBox (n+1)) z).card : ℝ) / (sampleBox (n+1)).card) : ℂ) *
        (spinTwoPoint ν z : ℂ) := by
  let S := sampleBox (n+1)
  let f (p : FrequencyTorus) := (periodogram ν S p).re
  have hc : Continuous f := Complex.continuous_re.comp (continuous_periodogram ν S)
  have hm := (hc.div_const (S.card:ℝ)).measurable.ennreal_ofReal
  change (∫ p, mFourier z p ∂(torusHaar (Fin 3)).withDensity
    fun p => ENNReal.ofReal (f p / S.card)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (p : FrequencyTorus) :
      (ENNReal.ofReal (f p / S.card)).toReal • mFourier z p =
        (mFourier z p * periodogram ν S p) / (S.card:ℂ) := by
    rw [ENNReal.toReal_ofReal (div_nonneg (periodogram_nonneg ht S p) (by positivity)),
      Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast,periodogram_real ht]
    ring
  simp only [he,integral_div,integral_periodogram_mode,Complex.ofReal_div,
    Complex.ofReal_natCast,S]
  ring

def RepresentsSpinCorrelation (ν : ProbabilityMeasure (SpinConfiguration N))
    (ρ : ProbabilityMeasure FrequencyTorus) : Prop :=
  ∀ z : Site, (∫ p, mFourier z p ∂ρ.toMeasure) = (spinTwoPoint ν z : ℂ)

theorem exists_unique_spin_spectral_measure (ht : IsTranslationInvariant ν) :
    ∃! ρ, RepresentsSpinCorrelation ν ρ := by
  obtain ⟨ρ,φ,hφ,hu⟩ := CompactSpace.tendsto_subseq (torusApproximation ht)
  have hρ : RepresentsSpinCorrelation ν ρ := by
    intro z
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hu
      (BoundedContinuousFunction.mkOfCompact (mFourier z))
    have h2 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (overlap_ratio_limit z)).mul_const (spinTwoPoint ν z : ℂ)).comp hφ.tendsto_atTop
    rw [Complex.ofReal_one,one_mul] at h2
    exact tendsto_nhds_unique_of_eventuallyEq h1 h2
      (Eventually.of_forall fun j => torusApproximation_mode ht (φ j) z)
  refine ⟨ρ,hρ,fun ρ' hρ' => ProbabilityMeasure.toMeasure_injective ?_⟩
  exact measure_eq_of_modes fun z => (hρ' z).trans (hρ z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
