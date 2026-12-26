module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Swap
import Mathlib.Tactic

/-! Transport two densities by the paired replacement. The discarded
likelihood has unit integral, so the nonnegative test may be arbitrary
on the first output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {A : Type} [MeasurableSpace A] {μ ν π : Measure A} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure π] {r : A → A → A} {P W Q : A → ℝ}
  {F : A → ℝ≥0∞} {D : Set A} {c : ℝ}

private theorem exchange_integral (hr : MeasurePreserving (pair r) (μ.prod μ) (μ.prod μ))
    {p q : A → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    (h1 : (∫⁻ x, q x ∂μ) = 1) (C : ℝ≥0∞) :
    (∫⁻ z, C * (p (r z.1 z.2) * q (r z.2 z.1)) ∂μ.prod μ) =
      C * ∫⁻ x, p x ∂μ := by
  have hm : Measurable fun z : A × A => C * (p z.1 * q z.2) :=
    measurable_const.mul ((hp.comp measurable_fst).mul (hq.comp measurable_snd))
  refine (hr.lintegral_comp hm).trans ?_
  rw [lintegral_const_mul (f := fun z : A × A => p z.1 * q z.2) _ ((hp.comp measurable_fst).mul (hq.comp measurable_snd)),
    lintegral_prod_mul hp.aemeasurable hq.aemeasurable, h1, mul_one]

theorem transport (hr : MeasurePreserving (pair r) (μ.prod μ) (μ.prod μ)) (hd : MeasurableSet D)
    (hP : Measurable P) (hW : Measurable W) (hQ : Measurable Q) (h0 : ∀ x, 0 ≤ P x)
    (hν : ν = μ.withDensity fun x => ENNReal.ofReal (P x))
    (hπ : π = μ.withDensity fun x => ENNReal.ofReal (W x))
    (hq : (∫⁻ x, ENNReal.ofReal (Q x) ∂μ) = 1) (hc : 0 ≤ c)
    (h : ∀ x y, x ∈ D → P x * W y ≤ c * P (r x y) * Q (r y x)) (hf : Measurable F) :
    (∫⁻ x in D, ∫⁻ y, F (r x y) ∂π ∂ν) ≤ ENNReal.ofReal c * ∫⁻ x, F x ∂ν := by
  have hm : Measurable fun z : A × A => F (r z.1 z.2) := hf.comp hr.measurable.fst
  have hs : MeasurableSet (D ×ˢ (Set.univ : Set A)) := hd.prod MeasurableSet.univ
  have he := setLIntegral_prod (μ := ν) (ν := π) (s := D) (t := Set.univ) _ hm.aemeasurable
  simp only [Measure.restrict_univ] at he
  rw [← he, hν, hπ, prod_withDensity hP.ennreal_ofReal hW.ennreal_ofReal,
    setLIntegral_withDensity_eq_setLIntegral_mul _ _ hm hs,
    lintegral_withDensity_eq_lintegral_mul _ hP.ennreal_ofReal hf]
  · let p (x : A) := ENNReal.ofReal (P x) * F x
    let q (x : A) := ENNReal.ofReal (Q x)
    have hp : Measurable p := hP.ennreal_ofReal.mul hf
    have hq' : Measurable q := hQ.ennreal_ofReal
    refine le_trans ?_ (exchange_integral hr hp hq' hq (ENNReal.ofReal c)).le
    refine le_trans (setLIntegral_mono' hs fun z hz => ?_) (setLIntegral_le_lintegral _ _)
    have h1 := ENNReal.ofReal_le_ofReal (h z.1 z.2 hz.1)
    rw [ENNReal.ofReal_mul (h0 _), ENNReal.ofReal_mul (mul_nonneg hc (h0 _)),
      ENNReal.ofReal_mul hc] at h1
    dsimp only [Pi.mul_apply, p, q]
    exact (mul_le_mul_left h1 (F (r z.1 z.2))).trans_eq (by ac_rfl)
  exact (hP.ennreal_ofReal.comp measurable_fst).mul (hW.ennreal_ofReal.comp measurable_snd)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
