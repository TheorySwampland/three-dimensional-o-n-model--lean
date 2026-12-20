module

public import ONModel3D.StatisticalMechanics.LayerChain.Product
public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! With the middle factor observed, the three-layer identity is
equivalent to the vanishing of a centered integral. See
center-plane/short.md, lines 26–30 and 46–54. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory CenterPlane

variable {N : ℕ+} (μ : Measure (SpinConfiguration N)) (U : Set Site)
  (F G H : C(SpinConfiguration N, ℝ))

theorem conditionalProduct_swap :
    conditionalProduct μ (observed N U) F G H = conditionalProduct μ (observed N U) H G F := by
  apply integral_congr_ae
  filter_upwards with σ
  ac_rfl

variable [IsFiniteMeasure μ]

theorem integrable_right :
    Integrable (fun σ => F σ * G σ * (μ[⇑H | observed N U]) σ) μ := by
  have hi : Integrable (fun σ => F σ * G σ) μ :=
    (F.continuous.mul G.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh : Integrable (μ[⇑H | observed N U]) μ := integrable_condExp
  have hb : ∀ᵐ σ ∂μ, ‖(μ[⇑H | observed N U]) σ‖ ≤ ‖H‖ := by
    simp only [Real.norm_eq_abs]
    exact condExp_abs_le μ (observed N U) (fun σ => by
      rw [← Real.norm_eq_abs]
      exact H.norm_coe_le_norm σ)
  exact hi.mul_bdd hh.aestronglyMeasurable hb

theorem conditionalProduct_eq_right (hG : DependsOn ⇑G U) :
    conditionalProduct μ (observed N U) F G H =
      ∫ σ, F σ * G σ * (μ[⇑H | observed N U]) σ ∂μ := by
  have hm : StronglyMeasurable[observed N U] (⇑G * (μ[⇑H | observed N U])) :=
    (measurable_observed G.continuous.measurable hG).stronglyMeasurable.mul
      stronglyMeasurable_condExp
  have hi : Integrable (⇑F * (⇑G * (μ[⇑H | observed N U]))) μ := by
    rw [← mul_assoc]
    exact integrable_right μ U F G H
  have he := condExp_mul_of_stronglyMeasurable_right hm hi
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  have h := (integral_congr_ae he).symm.trans (integral_condExp (observed_le N U))
  simpa only [conditionalProduct, Pi.mul_apply, mul_assoc] using h

theorem conditionalProduct_iff_centered (hG : DependsOn ⇑G U) :
    (∫ σ, F σ * G σ * H σ ∂μ) = conditionalProduct μ (observed N U) F G H ↔
      (∫ σ, F σ * G σ * (H σ - (μ[⇑H | observed N U]) σ) ∂μ) = 0 := by
  have hi : Integrable (fun σ => F σ * G σ * H σ) μ :=
    ((F.continuous.mul G.continuous).mul H.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [mul_sub, conditionalProduct_eq_right μ U F G H hG,
    integral_sub hi (integrable_right μ U F G H), sub_eq_zero]

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
