module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.BochnerBasic
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Overlap
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Cubic spectral approximation for one real scalar observable.
As in Critical.Periodogram and Critical.Bochner, the Haar density has
character moments given by the overlap ratio. Its positivity here follows
from two scalar second moments. No decay or absolute continuity of the
limiting spectral measure is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter UnitAddTorus
open scoped ComplexConjugate Topology ENNReal
open Critical (FrequencyTorus torusHaar integral_mode_pair measure_eq_of_modes
  sampleBox sampleBox_card overlapping overlap_ratio_limit)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {A : C(Spin N,ℝ)}

private def scalarPeriodogram (G : Site → ℝ) (S : Finset Site) (p : FrequencyTorus) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ S, (mFourier x p * conj (mFourier y p)) * (G (y-x) : ℂ)

private theorem continuous_scalarPeriodogram (G : Site → ℝ) (S : Finset Site) :
    Continuous (scalarPeriodogram G S) := by
  unfold scalarPeriodogram
  fun_prop

private theorem scalarPeriodogram_real (ht : IsTranslationInvariant ν)
    (A : C(Spin N,ℝ)) (S : Finset Site) (p : FrequencyTorus) :
    ((scalarPeriodogram (corr ν A) S p).re : ℂ) = scalarPeriodogram (corr ν A) S p := by
  apply Complex.conj_eq_iff_re.mp
  simp only [scalarPeriodogram,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm (conj _),← neg_sub y x,corr_neg ht]

private theorem scalarPeriodogram_nonneg (ht : IsTranslationInvariant ν)
    (A : C(Spin N,ℝ)) (S : Finset Site) (p : FrequencyTorus) :
    0 ≤ (scalarPeriodogram (corr ν A) S p).re := by
  let u (x : Site) := (mFourier x p).re
  let v (x : Site) := (mFourier x p).im
  have he : (scalarPeriodogram (corr ν A) S p).re =
      (∫ σ, (∑ x ∈ S, u x * A (σ x))^2 ∂ν.toMeasure) +
      (∫ σ, (∑ x ∈ S, v x * A (σ x))^2 ∂ν.toMeasure) := by
    rw [integral_sq_sum_eq_corr ht,integral_sq_sum_eq_corr ht]
    simp only [scalarPeriodogram,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.conj_re,Complex.conj_im,mul_neg,
      sub_neg_eq_add,add_mul,Finset.sum_add_distrib,u,v]
  rw [he]
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private theorem integral_scalarPeriodogram_mode (G : Site → ℝ) (S : Finset Site) (z : Site) :
    (∫ p, mFourier z p * scalarPeriodogram G S p ∂torusHaar (Fin 3)) =
      ((overlapping S z).card : ℂ) * (G z : ℂ) := by
  let U (x y : Site) (p : FrequencyTorus) :=
    mFourier z p * ((mFourier x p * conj (mFourier y p)) * (G (y-x) : ℂ))
  have hi (x y) : Integrable (U x y) (torusHaar (Fin 3)) :=
    (by unfold U; fun_prop : Continuous (U x y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm (x y : Site) : (∫ p, U x y p ∂torusHaar (Fin 3)) =
      if y = z+x then (G z : ℂ) else 0 := by
    simp only [U,← mul_assoc,← mFourier_add,integral_mul_const,integral_mode_pair]
    split
    · next h => rw [h,add_sub_cancel_right,one_mul]
    · rw [zero_mul]
  have hx (x : Site) : (∫ p, ∑ y ∈ S, U x y p ∂torusHaar (Fin 3)) =
      if z+x ∈ S then (G z : ℂ) else 0 := by
    rw [integral_finsetSum _ (fun y _ => hi x y)]
    simp [hm]
  have he (p) : mFourier z p * scalarPeriodogram G S p = ∑ x ∈ S, ∑ y ∈ S, U x y p := by
    simp only [scalarPeriodogram,Finset.mul_sum,U]
  simp only [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp only [hx,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,overlapping]

private theorem integral_scalarPeriodogram (ht : IsTranslationInvariant ν) (ha : Normalized ν A)
    (S : Finset Site) :
    (∫ p, (scalarPeriodogram (corr ν A) S p).re ∂torusHaar (Fin 3)) = (S.card : ℝ) := by
  have he : overlapping S 0 = S := by ext; simp [overlapping]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [scalarPeriodogram_real ht]
  simpa only [mFourier_zero,ContinuousMap.one_apply,one_mul,he,corr_zero ha,
    Complex.ofReal_one,mul_one,Complex.ofReal_natCast] using
      integral_scalarPeriodogram_mode (corr ν A) S 0

private def scalarApproximation (ht : IsTranslationInvariant ν) (ha : Normalized ν A)
    (n : ℕ) : ProbabilityMeasure FrequencyTorus := by
  let S := sampleBox (n+1)
  let f (p : FrequencyTorus) := (scalarPeriodogram (corr ν A) S p).re
  have hc : Continuous f :=
    Complex.continuous_re.comp (continuous_scalarPeriodogram (corr ν A) S)
  have hm : (0 : ℝ) < S.card := by unfold S; rw [sampleBox_card]; positivity
  refine ⟨(torusHaar (Fin 3)).withDensity (fun p => ENNReal.ofReal (f p / S.card)),?_⟩
  constructor
  have hi := hc.integrable_of_hasCompactSupport
    (μ := torusHaar (Fin 3)) (.of_compactSpace _)
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (Eventually.of_forall
      fun p => div_nonneg (scalarPeriodogram_nonneg ht A S p) hm.le),integral_div]
  unfold f
  rw [integral_scalarPeriodogram ht ha,div_self hm.ne',ENNReal.ofReal_one]

private theorem scalarApproximation_mode (ht : IsTranslationInvariant ν) (ha : Normalized ν A)
    (n : ℕ) (z : Site) :
    (∫ p, mFourier z p ∂(scalarApproximation ht ha n).toMeasure) =
      (↑(((overlapping (sampleBox (n+1)) z).card : ℝ) / (sampleBox (n+1)).card) : ℂ) *
        (corr ν A z : ℂ) := by
  let S := sampleBox (n+1)
  let f (p : FrequencyTorus) := (scalarPeriodogram (corr ν A) S p).re
  have hc : Continuous f :=
    Complex.continuous_re.comp (continuous_scalarPeriodogram (corr ν A) S)
  have hm := (hc.div_const (S.card:ℝ)).measurable.ennreal_ofReal
  change (∫ p, mFourier z p ∂(torusHaar (Fin 3)).withDensity
    fun p => ENNReal.ofReal (f p / S.card)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (p : FrequencyTorus) :
      (ENNReal.ofReal (f p / S.card)).toReal • mFourier z p =
        (mFourier z p * scalarPeriodogram (corr ν A) S p) / (S.card:ℂ) := by
    rw [ENNReal.toReal_ofReal (div_nonneg (scalarPeriodogram_nonneg ht A S p) (by positivity)),
      Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast,scalarPeriodogram_real ht]
    ring
  simp only [he,integral_div,integral_scalarPeriodogram_mode,Complex.ofReal_div,
    Complex.ofReal_natCast,S]
  ring

theorem Represents.unique {G : Site → ℝ} {ρ ρ' : ProbabilityMeasure FrequencyTorus}
    (hρ : Represents G ρ) (hρ' : Represents G ρ') : ρ = ρ' :=
  ProbabilityMeasure.toMeasure_injective
    (measure_eq_of_modes fun z => (hρ z).trans (hρ' z).symm)

theorem exists_unique_spectral_measure (ht : IsTranslationInvariant ν) (ha : Normalized ν A) :
    ∃! ρ, Represents (corr ν A) ρ := by
  obtain ⟨ρ,φ,hφ,hu⟩ := CompactSpace.tendsto_subseq (scalarApproximation ht ha)
  have hρ : Represents (corr ν A) ρ := by
    intro z
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hu
      (BoundedContinuousFunction.mkOfCompact (mFourier z))
    have h2 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (overlap_ratio_limit z)).mul_const (corr ν A z : ℂ)).comp hφ.tendsto_atTop
    rw [Complex.ofReal_one,one_mul] at h2
    exact tendsto_nhds_unique_of_eventuallyEq h1 h2
      (Eventually.of_forall fun j => scalarApproximation_mode ht ha (φ j) z)
  exact ⟨ρ,hρ,fun _ hρ' => hρ'.unique hρ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
