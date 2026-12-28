module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Palm

/-! # Counting reports over a shared random parameter

A common orientation may enter every cell and reading. If its value
does not change the intensity or the recorded probability law, counting
the reports retains that orientation with its original distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open scoped ENNReal

variable {Ω I Ξ J Y : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace Ξ]
  [MeasurableSpace J] [MeasurableSpace Y]
  [Countable I] [MeasurableSingletonClass I]
  {S : Ω → Finset I} {μ : Measure Ω} {ρ : ℝ} {π : ProbabilityMeasure Ξ}
  {record : Ω × I → Ξ}

theorem counted_lintegral (hs : MeasurableSet (hits S)) {F : Ω × I → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ p, F p ∂counted μ S) = ∫⁻ ω, ∑ i ∈ S ω, F (ω,i) ∂μ := by
  rw [counted, ← lintegral_indicator hs, lintegral_prod _ (hF.indicator hs).aemeasurable]
  refine lintegral_congr fun ω => ?_
  change (∫⁻ i, (S ω : Set I).indicator (fun i => F (ω,i)) i ∂Measure.count) = _
  rw [lintegral_indicator (S ω).measurableSet]
  simp only [lintegral_finset (S ω), Measure.count_singleton, mul_one]

theorem Palm.lintegral (h : Palm μ S ρ π record) {f : Ξ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ ω, ∑ i ∈ S ω, f (record (ω,i)) ∂μ) =
      ENNReal.ofReal ρ * ∫⁻ y, f y ∂π.toMeasure := by
  rw [← counted_lintegral (F := fun p => f (record p)) h.measurable (hf.comp h.law.measurable)]
  rw [← lintegral_map hf h.law.measurable, h.law.map_eq, lintegral_smul_measure, smul_eq_mul]

theorem Palm.of_lintegral (hs : MeasurableSet (hits S)) (hp : 0 < ρ)
    (hm : Measurable record)
    (h : ∀ f : Ξ → ℝ≥0∞, Measurable f →
      (∫⁻ ω, ∑ i ∈ S ω, f (record (ω,i)) ∂μ) =
        ENNReal.ofReal ρ * ∫⁻ y, f y ∂π.toMeasure) :
    Palm μ S ρ π record := by
  refine ⟨hs,hp,hm,?_⟩
  ext A ha
  rw [← lintegral_indicator_one ha, lintegral_map (measurable_one.indicator ha) hm,
    counted_lintegral (F := fun p => A.indicator 1 (record p)) hs ((measurable_one.indicator ha).comp hm)]
  exact (h _ (measurable_one.indicator ha)).trans
    (by rw [lintegral_indicator_one ha, smul_apply, smul_eq_mul])

theorem Palm.tag [Countable J] [MeasurableSingletonClass J]
    (h : Palm μ S ρ π record) (e : I ↪ J) (T : Ω → Finset J)
    (he : ∀ ω, T ω = (S ω).map e) (ht : MeasurableSet (hits T))
    {F : Ω × J → Ξ} (hm : Measurable F) (hf : ∀ ω i, F (ω,e i) = record (ω,i)) :
    Palm μ T ρ π F := by
  refine Palm.of_lintegral ht h.positive hm ?_
  intro f hF
  rw [← h.lintegral hF]
  exact lintegral_congr fun ω => by simp only [he,Finset.sum_map,hf]

theorem measurable_counted_sum (hs : MeasurableSet (hits S)) {F : Ω × I → ℝ≥0∞}
    (hF : Measurable F) : Measurable (fun ω => ∑ i ∈ S ω, F (ω,i)) := by
  have he (ω : Ω) :
      (∫⁻ i, (hits S).indicator F (ω,i) ∂Measure.count) = ∑ i ∈ S ω, F (ω,i) := by
    change (∫⁻ i, (S ω : Set I).indicator (fun i => F (ω,i)) i ∂Measure.count) = _
    rw [lintegral_indicator (S ω).measurableSet]
    simp only [lintegral_finset (S ω), Measure.count_singleton, mul_one]
  simp_rw [← he]
  exact (hF.indicator hs).lintegral_prod_right'

/-- A common parameter, such as a rotation, is kept with its original
law while recording the configuration seen from the root. -/
theorem Palm.fiber [SFinite μ] (ν : ProbabilityMeasure Y)
    (T : Y → Ω → Finset I) (R : Y → Ω × I → Ξ)
    (h : ∀ y, Palm μ (T y) ρ π (R y)) (hp : 0 < ρ)
    (hm : MeasurableSet (hits fun p : Y × Ω => T p.1 p.2))
    (hr : Measurable (fun p : (Y × Ω) × I => (p.1.1, R p.1.1 (p.1.2,p.2)))) :
    Palm (ν.toMeasure.prod μ) (fun p => T p.1 p.2) ρ (ν.prod π)
      (fun p => (p.1.1,R p.1.1 (p.1.2,p.2))) := by
  refine Palm.of_lintegral hm hp hr ?_
  intro f hf
  erw [lintegral_prod _ (measurable_counted_sum hm (hf.comp hr)).aemeasurable]
  rw [ProbabilityMeasure.toMeasure_prod, lintegral_prod _ hf.aemeasurable,
    ← lintegral_const_mul _ hf.lintegral_prod_right']
  exact lintegral_congr fun y => (h y).lintegral (hf.comp measurable_prodMk_left)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
