module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! A signed exterior test measures the absolute difference of the two projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory
open Recovery.Relay.Label (integral_mul_condExp)

variable {Ω : Type*} [m : MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {D Y : MeasurableSpace Ω} {p q : Ω → ℝ} {ε : ℝ}

/-- Bounded exterior tests control the mean absolute difference on every smaller record. -/
theorem conditional_test_error (hD : D ≤ Y) (hY : Y ≤ m)
    (hp : Integrable p ν) (hq : Integrable q ν)
    (h : ∀ s : Ω → ℝ, Measurable[Y] s → (∀ᵐ x ∂ν, |s x| ≤ 1) →
      |∫ x, (p x - q x) * s x ∂ν| ≤ ε) :
    (∫ x, |(ν[p | D]) x - (ν[q | D]) x| ∂ν) ≤ ε := by
  let _ : MeasurableSpace Ω := m
  let H := ν[p - q | D]
  let s (x : Ω) : ℝ := if 0 ≤ H x then 1 else -1
  have hH : Measurable[D] H := stronglyMeasurable_condExp.measurable
  have hI : MeasurableSet[D] (H ⁻¹' Set.Ici (0 : ℝ)) := hH measurableSet_Ici
  have hsD : Measurable[D] s :=
    Measurable.ite hI measurable_const measurable_const
  have hs (x : Ω) : |s x| = 1 := by unfold s; split_ifs <;> norm_num
  have hsi : Integrable ((p - q) * s) ν :=
    (hp.sub hq).mul_bdd (hsD.mono (hD.trans hY) le_rfl).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,hs])
  have he (x : Ω) : H x * s x = |H x| := by
    by_cases hx : 0 ≤ H x
    · simp [s,hx,abs_of_nonneg hx]
    · simp [s,hx,abs_of_nonpos (le_of_not_ge hx)]
  calc
    _ = ∫ x, |H x| ∂ν :=
      integral_congr_ae ((condExp_sub hp hq D).symm.fun_comp abs)
    _ = ∫ x, (p x - q x) * s x ∂ν := by
      calc
        _ = ∫ x, H x * s x ∂ν := integral_congr_ae (.of_forall fun x => (he x).symm)
        _ = _ := (integral_mul_condExp (hD.trans hY) (hp.sub hq) hsD hsi).symm
    _ ≤ _ := (le_abs_self _).trans (h s (hsD.mono hD le_rfl) (.of_forall fun x => (hs x).le))

/-- Uniform approximation before projection bounds the projected error in mean absolute value. -/
theorem conditional_uniform_error (hp : Integrable p ν) (hq : Integrable q ν)
    (h : ∀ x, |p x - q x| ≤ ε) :
    (∫ x, |(ν[p | D]) x - (ν[q | D]) x| ∂ν) ≤ ε := by
  calc
    _ = ∫ x, |(ν[p - q | D]) x| ∂ν :=
      integral_congr_ae ((condExp_sub hp hq D).symm.fun_comp abs)
    _ ≤ ∫ x, |p x - q x| ∂ν := integral_abs_condExp_le (p - q)
    _ ≤ ∫ _ : Ω, ε ∂ν := integral_mono (hp.sub hq).abs (integrable_const _) h
    _ = ε := by simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
