module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.FieldSimp

/-! Ward identities for a real tilt of an invariant compact law.
The change of variables absorbs the exponential increment. Testing
with the constant one gives the zero mean of the score. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared (integral_variation)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω) {φ : ℝ → Ω → Ω} {F G E D : Ω → ℝ}
  (hφ : Continuous (Function.uncurry φ)) (h0 : ∀ x, φ 0 x = x)
  (hinv : ∀ t (A : Ω → ℝ), (∫ x, A (φ t x) ∂μ.toMeasure) = ∫ x, A x ∂μ.toMeasure)

include hφ h0 hinv

private theorem variation_tilted (hF : Continuous F) (hG : Continuous G)
    (hE : Continuous E) (hD : Continuous D)
    (hdF : ∀ t x, HasDerivAt (fun r => F (φ r x)) (G (φ t x)) t)
    (hdE : ∀ t x, HasDerivAt (fun r => E (φ r x)) (-D (φ t x)) t) :
    (∫ x, G x ∂μ.toMeasure.tilted E) = ∫ x, F x * D x ∂μ.toMeasure.tilted E := by
  have hi : Integrable (fun x => Real.exp (E x)) μ.toMeasure :=
    hE.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have : IsProbabilityMeasure (μ.toMeasure.tilted E) := isProbabilityMeasure_tilted hi
  refine (integral_variation (μ := μ.toMeasure.tilted E) (β := 1) hφ h0
    hF hG hE hD hdF hdE ?_).trans (one_mul _)
  intro t
  let Z := ∫ x, Real.exp (E x) ∂μ.toMeasure
  have hz : 0 < Z := integral_exp_pos hi
  simp only [integral_tilted, smul_eq_mul, one_mul]
  refine Eq.trans ?_ (hinv t (fun x => Real.exp (E x) / Z * F x))
  apply integral_congr_ae
  filter_upwards with x
  change Real.exp (E x) / Z * (F (φ t x) * Real.exp (E (φ t x) - E x)) = _
  rw [Real.exp_sub]
  field_simp

theorem integral_tilted_score_zero (hE : Continuous E) (hD : Continuous D)
    (hdE : ∀ t x, HasDerivAt (fun r => E (φ r x)) (-D (φ t x)) t) :
    (∫ x, D x ∂μ.toMeasure.tilted E) = 0 := by
  have h := variation_tilted μ hφ h0 hinv (F := fun _ => 1) (G := fun _ => 0)
    continuous_const continuous_const hE hD (fun t _ => hasDerivAt_const t _) hdE
  simpa only [integral_zero, one_mul] using h.symm

theorem integral_tilted_ward (hF : Continuous F) (hG : Continuous G)
    (hE : Continuous E) (hD : Continuous D)
    (hdF : ∀ t x, HasDerivAt (fun r => F (φ r x)) (G (φ t x)) t)
    (hdE : ∀ t x, HasDerivAt (fun r => E (φ r x)) (-D (φ t x)) t) :
    (∫ x, G x ∂μ.toMeasure.tilted E) = covariance F D (μ.toMeasure.tilted E) := by
  have : IsProbabilityMeasure (μ.toMeasure.tilted E) :=
    isProbabilityMeasure_tilted (hE.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [covariance_eq_sub (hF.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hD.memLp_of_hasCompactSupport (.of_compactSpace _)),
    integral_tilted_score_zero μ hφ h0 hinv hE hD hdE, mul_zero, sub_zero]
  exact variation_tilted μ hφ h0 hinv hF hG hE hD hdF hdE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
