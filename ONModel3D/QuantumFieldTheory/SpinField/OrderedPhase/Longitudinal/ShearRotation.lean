module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same-site rotation identity of os/vector/shear.md, lines 23–33.
Both pairs turn by the same angle. Differentiation of a single fourth
moment yields the identity, and the half and quarter turns give the
vanishing moments. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram.Infrared (hasDerivAt_integral_compact)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Invariance in law under simultaneous planar rotation of two pairs. -/
def IsShearInvariant (μ : ProbabilityMeasure Ω) (Y C B D : Ω → ℝ) : Prop :=
  ∀ (t : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ),
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) →
    (∫ x, F (Real.cos t * Y x - Real.sin t * C x) (Real.sin t * Y x + Real.cos t * C x)
      (Real.cos t * B x - Real.sin t * D x) (Real.sin t * B x + Real.cos t * D x)
      ∂μ.toMeasure) = ∫ x, F (Y x) (C x) (B x) (D x) ∂μ.toMeasure

variable {Y C B D : Ω → ℝ} {μ : ProbabilityMeasure Ω}

theorem IsShearInvariant.integral_first (h : IsShearInvariant μ Y C B D) :
    (∫ x, Y x ∂μ.toMeasure) = 0 := by
  have he := h Real.pi (fun y _ _ _ => y) (by fun_prop)
  simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero, integral_neg] at he
  linarith only [he]

theorem IsShearInvariant.integral_squares_sub (h : IsShearInvariant μ Y C B D) :
    (∫ x, Y x ^ 2 - C x ^ 2 ∂μ.toMeasure) = 0 := by
  have he := h (Real.pi / 2) (fun y c _ _ => y ^ 2 - c ^ 2) (by fun_prop)
  have hn : -(∫ x, Y x ^ 2 - C x ^ 2 ∂μ.toMeasure) =
      ∫ x, Y x ^ 2 - C x ^ 2 ∂μ.toMeasure := by
    rw [← integral_neg]
    simpa only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
      add_zero, neg_sq, neg_sub] using he
  linarith only [hn]

theorem IsShearInvariant.integral_squares_sub_mul (h : IsShearInvariant μ Y C B D) :
    (∫ x, (Y x ^ 2 - C x ^ 2) * B x ∂μ.toMeasure) = 0 := by
  have he := h Real.pi (fun y c b _ => (y ^ 2 - c ^ 2) * b) (by fun_prop)
  simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero, zero_add,
    neg_sq, mul_neg, integral_neg] at he
  linarith only [he]

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem integral_shear_identity (μ : ProbabilityMeasure Ω) (hY : Continuous Y) (hC : Continuous C)
    (hB : Continuous B) (hD : Continuous D)
    (hi : ∀ t : ℝ, (∫ x, (Real.cos t * Y x - Real.sin t * C x) *
        (Real.sin t * Y x + Real.cos t * C x) * (Real.cos t * B x - Real.sin t * D x)^2
        ∂μ.toMeasure) = ∫ x, Y x * C x * B x ^ 2 ∂μ.toMeasure) :
    (∫ x, (Y x ^ 2 - C x ^ 2) * B x ^ 2 ∂μ.toMeasure) =
      2 * ∫ x, Y x * C x * B x * D x ∂μ.toMeasure := by
  let U (P Q : Ω → ℝ) (t : ℝ) (x : Ω) := Real.cos t * P x - Real.sin t * Q x
  let V (P Q : Ω → ℝ) (t : ℝ) (x : Ω) := Real.sin t * P x + Real.cos t * Q x
  let A (t : ℝ) (x : Ω) := U Y C t x * V Y C t x * U B D t x ^ 2
  let A' (t : ℝ) (x : Ω) := (U Y C t x ^ 2 - V Y C t x ^ 2) * U B D t x ^ 2 -
    2 * (U Y C t x * V Y C t x * U B D t x * V B D t x)
  have hu (P Q : Ω → ℝ) (t : ℝ) (x : Ω) :
      HasDerivAt (fun r => U P Q r x) (-V P Q t x) t := by
    refine (((Real.hasDerivAt_cos t).mul_const (P x)).sub
      ((Real.hasDerivAt_sin t).mul_const (Q x))).congr_deriv ?_
    unfold V
    ring
  have hv (P Q : Ω → ℝ) (t : ℝ) (x : Ω) :
      HasDerivAt (fun r => V P Q r x) (U P Q t x) t := by
    refine (((Real.hasDerivAt_sin t).mul_const (P x)).add
      ((Real.hasDerivAt_cos t).mul_const (Q x))).congr_deriv ?_
    unfold U
    ring
  have hd (t : ℝ) (x : Ω) : HasDerivAt (fun r => A r x) (A' t x) t := by
    refine (((hu Y C t x).mul (hv Y C t x)).mul ((hu B D t x).pow 2)).congr_deriv ?_
    simp only [A', Pi.mul_apply, Pi.pow_apply]
    ring
  have ha (t : ℝ) : Continuous (A t) := by
    unfold A U V
    fun_prop
  have hb : Continuous (Function.uncurry A') := by
    unfold Function.uncurry A' U V
    fun_prop
  have ht := hasDerivAt_integral_compact (μ := μ.toMeasure) A A' ha hb hd 0
  have hconst := hasDerivAt_const (0 : ℝ) (∫ x, Y x * C x * B x ^ 2 ∂μ.toMeasure)
  have hz := ht.unique (hconst.congr_of_eventuallyEq (Eventually.of_forall hi))
  have h₁ : Integrable (fun x => (Y x ^ 2 - C x ^ 2) * B x ^ 2) μ.toMeasure :=
    (((hY.pow 2).sub (hC.pow 2)).mul (hB.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h₂ : Integrable (fun x => Y x * C x * B x * D x) μ.toMeasure :=
    (((hY.mul hC).mul hB).mul hD).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [A', U, V, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add] at hz
  rwa [integral_sub h₁ (h₂.const_mul 2), integral_const_mul, sub_eq_zero] at hz

theorem IsShearInvariant.identity (h : IsShearInvariant μ Y C B D)
    (hY : Continuous Y) (hC : Continuous C) (hB : Continuous B) (hD : Continuous D) :
    (∫ x, (Y x ^ 2 - C x ^ 2) * B x ^ 2 ∂μ.toMeasure) =
      2 * ∫ x, Y x * C x * B x * D x ∂μ.toMeasure :=
  integral_shear_identity μ hY hC hB hD fun t => h t (fun y c b _ => y * c * b ^ 2)
    (by fun_prop)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
