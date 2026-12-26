module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Definition
import Mathlib.Tactic

/-! A fresh sample controls a bad event under a weight with a bounded
one-block ratio. Only integrability of the weight is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside

open MeasureTheory Finset
open Four.Stream
open scoped ENNReal

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {F : X → ℝ} {d : Ω → X} {K : ℝ}

private theorem integrate (hd : MeasurePreserving d μ ν) (hm : Measurable F) :
    (∫ x, F (d x) ∂μ) = ∫ y, F y ∂ν := by
  rw [← hd.map_eq, integral_map hd.aemeasurable hm.aestronglyMeasurable]

theorem replace_le [IsProbabilityMeasure μ] {r : Ω × Ω → X} {A : Set X} {B : Set Ω}
    (hd : MeasurePreserving d μ ν) (hr : MeasurePreserving r (μ.prod μ) ν)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hK : 0 ≤ K)
    (hm : Measurable F) (hi : Integrable F ν) (hf : ∀ x, 0 ≤ F x)
    (hc : ∀ u, r u ∈ A → u.2 ∈ B) (hs : ∀ u, F (r u) ≤ K * F (d u.1)) :
    (∫ x in A, F x ∂ν) ≤ K * μ.real B * ∫ x, F x ∂ν := by
  have hn : Integrable (B.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator hb
  have ht : Integrable (fun u => (K * F (d u.1)) * B.indicator 1 u.2) (μ.prod μ) :=
    ((hd.integrable_comp_of_integrable hi).const_mul K).mul_prod hn
  rw [← integral_indicator ha, ← integrate hr (hm.indicator ha)]
  refine (integral_mono (hr.integrable_comp_of_integrable (hi.indicator ha)) ht
    fun u => ?_).trans_eq ?_
  · simp only [Function.comp_apply]
    by_cases hu : r u ∈ A
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hc u hu), Pi.one_apply, mul_one]
      exact hs u
    rw [Set.indicator_of_notMem hu]
    exact mul_nonneg (mul_nonneg hK (hf _)) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [integral_prod_mul (fun x => K * F (d x)) (B.indicator 1), integral_const_mul,
    integral_indicator_one hb, integrate hd hm]
  ring

theorem union_le {I : Type} (S : Finset I) {A : Set X} {B : I → Set X}
    (ha : MeasurableSet A) (hb : ∀ i, MeasurableSet (B i))
    (hc : ∀ x ∈ A, ∃ i ∈ S, x ∈ B i) (hi : Integrable F ν) (hf : ∀ x, 0 ≤ F x) :
    (∫ x in A, F x ∂ν) ≤ ∑ i ∈ S, ∫ x in B i, F x ∂ν := by
  have h (i : I) : Integrable ((B i).indicator F) ν := hi.indicator (hb i)
  rw [← integral_indicator ha]
  simp_rw [← integral_indicator (hb _)]
  rw [← integral_finsetSum _ (fun i _ => h i)]
  refine integral_mono (hi.indicator ha) (integrable_finsetSum S fun i _ => h i) fun x => ?_
  have hp (i : I) (_ : i ∈ S) : 0 ≤ (B i).indicator F x :=
    Set.indicator_nonneg (fun z _ => hf z) _
  by_cases hx : x ∈ A
  · obtain ⟨i, hi', hxi⟩ := hc x hx
    rw [Set.indicator_of_mem hx, ← Set.indicator_of_mem hxi F]
    exact single_le_sum hp hi'
  rw [Set.indicator_of_notMem hx]
  exact sum_nonneg hp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside
end
