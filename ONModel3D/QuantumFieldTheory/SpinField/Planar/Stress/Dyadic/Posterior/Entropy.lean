module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Entropy
public import ONModel3D.StatisticalMechanics.Directional.Processing
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# From information about a report to a total variation bound

Use the project binary report estimate on the two halves of a Hahn
decomposition. The distance here is Mathlib's full variation norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory InformationTheory
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report (pinsker_split)
open scoped ENNReal

variable {U : Type} [MeasurableSpace U] {P Q : Measure U}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private theorem event_bound (hac : P ≪ Q) (hi : Integrable (llr P Q) P)
    {s : Set U} (hs : MeasurableSet s) (hq : 0 < Q.real s) :
    P.real s * Real.log (P.real s / Q.real s) + Q.real s - P.real s ≤
      ∫ x in s, klFun (P.rnDeriv Q x).toReal ∂Q := by
  have he : (P.restrict s).rnDeriv (Q.restrict s) =ᵐ[Q.restrict s] P.rnDeriv Q := by
    have h : P.restrict s = (Q.restrict s).withDensity (P.rnDeriv Q) := by
      rw [← restrict_withDensity hs, Measure.withDensity_rnDeriv_eq P Q hac]
    rw [h]
    exact Measure.rnDeriv_withDensity _ (Measure.measurable_rnDeriv _ _)
  have hf : (fun x => klFun ((P.restrict s).rnDeriv (Q.restrict s) x).toReal)
      =ᵐ[Q.restrict s] (fun x => klFun (P.rnDeriv Q x).toReal) := by
    filter_upwards [he] with x hx
    rw [hx]
  have hu := ((integrable_klFun_rnDeriv_iff hac).mpr hi).restrict (s := s)
  have hv := mul_le_integral_rnDeriv_of_ac convexOn_klFun
    continuous_klFun.continuousWithinAt (hu.congr hf.symm) (hac.restrict s)
  rw [integral_congr_ae hf, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ] at hv
  refine le_trans (le_of_eq ?_) hv
  rw [klFun, mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hq.ne']

private theorem event_sum {s : Set U} (hs : MeasurableSet s) (P : Measure U)
    [IsProbabilityMeasure P] : P.real s + P.real sᶜ = 1 := by
  rw [measureReal_add_measureReal_compl hs, probReal_univ]

theorem pinsker (hk : klDiv P Q ≠ ⊤) : tvDist P Q ^ 2 ≤ 2 * (klDiv P Q).toReal := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hk
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  have hp := event_sum hs.measurableSet P
  have hq := event_sum hs.measurableSet Q
  have hz (s : Set U) (h : Q.real s = 0) : P.real s = 0 :=
    (measureReal_eq_zero_iff (μ := P)).mpr (hac ((measureReal_eq_zero_iff (μ := Q)).mp h))
  rw [hs.tvDist_eq]
  rcases (show 0 ≤ Q.real s from measureReal_nonneg).eq_or_lt with h|h
  · rw [show Q.real s - P.real s + (P.real sᶜ - Q.real sᶜ) = 0 by
        linarith only [hp, hq, h, hz s h.symm]]
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  rcases (show 0 ≤ Q.real sᶜ from measureReal_nonneg).eq_or_lt with h'|h'
  · rw [show Q.real s - P.real s + (P.real sᶜ - Q.real sᶜ) = 0 by
        linarith only [hp, hq, h', hz sᶜ h'.symm]]
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  have hv := pinsker_split (measureReal_nonneg (μ := P) (s := s))
    (measureReal_nonneg (μ := P) (s := sᶜ)) h h'
  rw [hp, hq, one_mul, div_one, div_one, div_one, Real.log_one, mul_zero, sub_zero] at hv
  have hu := (integrable_klFun_rnDeriv_iff hac).mpr hi
  rw [toReal_klDiv_eq_integral_klFun hac, ← integral_add_compl hs.measurableSet hu]
  have h₁ := event_bound hac hi hs.measurableSet h
  have h₂ := event_bound hac hi hs.measurableSet.compl h'
  linarith only [hv, hp, hq, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
