module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Ring

/-! Stability of the three-layer expression in center-plane/short.md,
lines 26–30. Only the outer factors depend on the conditioning algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory Filter

variable {X : Type*} {m : MeasurableSpace X} (μ : Measure X)

def conditionalProduct (U : MeasurableSpace X) (F G H : X → ℝ) : ℝ :=
  ∫ x, (μ[F | U]) x * G x * (μ[H | U]) x ∂μ

variable {F G H : X → ℝ} {U V : MeasurableSpace X} {K ε : ℝ}

theorem condExp_abs_le (U : MeasurableSpace X) (hF : ∀ x, |F x| ≤ K) :
    ∀ᵐ x ∂μ, |(μ[F | U]) x| ≤ K :=
  ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hF)

theorem integrable_conditionalProduct (U : MeasurableSpace X) (F : X → ℝ)
    (hG : @Measurable X ℝ m _ G) (hG' : ∀ x, |G x| ≤ K) (hH : ∀ x, |H x| ≤ K) :
    Integrable (fun x => (μ[F | U]) x * G x * (μ[H | U]) x) μ := by
  have hg : ∀ᵐ x ∂μ, ‖G x‖ ≤ K := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hG' x
  have hh : ∀ᵐ x ∂μ, ‖(μ[H | U]) x‖ ≤ K := by
    simpa only [Real.norm_eq_abs] using condExp_abs_le μ U hH
  have hFi : Integrable (μ[F | U]) μ := integrable_condExp
  have hHi : Integrable (μ[H | U]) μ := integrable_condExp
  exact (hFi.mul_bdd hG.aestronglyMeasurable hg).mul_bdd hHi.aestronglyMeasurable hh

private theorem abs_product_difference {a b g c d : ℝ} (hK : 0 ≤ K)
    (hb : |b| ≤ K) (hg : |g| ≤ K) (hc : |c| ≤ K) :
    |a * g * c - b * g * d| ≤ K^2 * (|a-b| + |c-d|) := by
  rw [show a * g * c - b * g * d = (g*c)*(a-b) + (b*g)*(c-d) by ring, mul_add]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, sq]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul hg hc (abs_nonneg _) hK) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul hb hg (abs_nonneg _) hK) (abs_nonneg _))

theorem abs_conditionalProduct_sub_le (hK : 0 ≤ K) (hG : @Measurable X ℝ m _ G)
    (hF' : ∀ x, |F x| ≤ K) (hG' : ∀ x, |G x| ≤ K) (hH' : ∀ x, |H x| ≤ K)
    (heF : (∫ x, |(μ[F | U]) x - (μ[F | V]) x| ∂μ) ≤ ε)
    (heH : (∫ x, |(μ[H | U]) x - (μ[H | V]) x| ∂μ) ≤ ε) :
    |conditionalProduct μ U F G H - conditionalProduct μ V F G H| ≤ 2 * K^2 * ε := by
  have hi (f : X → ℝ) : Integrable (fun x => |(μ[f | U]) x - (μ[f | V]) x|) μ :=
    (integrable_condExp.sub integrable_condExp).abs
  unfold conditionalProduct
  rw [← integral_sub (integrable_conditionalProduct μ U F hG hG' hH')
      (integrable_conditionalProduct μ V F hG hG' hH'), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((hi F).add (hi H)).const_mul (K^2)) ?_).trans ?_
  · filter_upwards [condExp_abs_le μ V hF', condExp_abs_le μ U hH'] with x hb hc
    rw [Real.norm_eq_abs]
    exact abs_product_difference hK hb (hG' x) hc
  · rw [integral_const_mul, integral_add' (hi F) (hi H)]
    exact (mul_le_mul_of_nonneg_left (add_le_add heF heH) (sq_nonneg K)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
end
