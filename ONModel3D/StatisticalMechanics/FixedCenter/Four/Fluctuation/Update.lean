module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Average

/-! Resample just one coordinate under a possibly nonidentical product
law. Both the physical and the free branch integrations use this rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Function
open scoped ENNReal

variable {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
  (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

theorem pair_update (i : I) :
    MeasurePreserving (fun p : (I → X) × (I → X) => update p.1 i (p.2 i))
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  let g (j : I) (q : X × X) := if j = i then q.2 else q.1
  have h (j : I) : MeasurePreserving (g j) ((μ j).prod (μ j)) (μ j) := by
    by_cases he : j = i
    · simp only [g, he, ↓reduceIte]
      exact measurePreserving_snd
    simp only [g, he, ↓reduceIte]
    exact measurePreserving_fst
  have he : (fun p : (I → X) × (I → X) => update p.1 i (p.2 i)) =
      fun p j => g j (p.1 j, p.2 j) := by
    funext p j
    by_cases hj : j = i
    · subst j; simp [g]
    simp [g, hj]
  rw [he]
  exact (measurePreserving_pi _ _ h).comp
    ((measurePreserving_arrowProdEquivProdArrow X X I μ μ).symm _)

theorem lintegral_update (i : I) {f : (I → X) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi μ) =
      ∫⁻ x, ∫⁻ z, f (update x i z) ∂μ i ∂Measure.pi μ := by
  have h := pair_update μ i
  rw [← h.lintegral_comp hf, lintegral_prod _ (by exact (hf.comp h.measurable).aemeasurable)]
  exact lintegral_congr fun x =>
    (measurePreserving_eval μ i).lintegral_comp (hf.comp (measurable_update x))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
