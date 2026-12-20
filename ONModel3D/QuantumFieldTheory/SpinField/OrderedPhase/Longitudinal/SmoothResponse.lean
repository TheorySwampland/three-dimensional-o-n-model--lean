module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.GaussianIndependence
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WeakTest

/-! The smooth test step in longitudinal-zero/proof.md, line 33 and
sparse.md, lines 83–87. The mixed moment assumption supplies the second
moments on the original probability space. The independent limit supplies
the product law used by the bounded continuous response test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    {ι : Type} {l : Filter ι} {E : ι → Ω → Field N} {ρ : FieldLaw N}
    {A : LinearMap.BilinForm ℝ (SpinSpace N)}

theorem tendsto_map_field {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hE : ∀ i, Measurable (E i)) (hl : HasFieldLimit l (fun i => μ.map (E i)) ρ)
    {F : Field N → Y} (hF : Continuous F) :
    Tendsto (fun i => μ.map (fun x => F (E i x))) l (𝓝 (ρ.map F)) := by
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl.1 hF).congr fun i => ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hF.measurable (hE i)

theorem tendsto_eval_sq (hE : ∀ i, Measurable (E i))
    (hl : HasFieldLimit l (fun i => μ.map (E i)) ρ) (f : SpinTest N) :
    (∀ i, Integrable (fun x => (E i x f)^2) μ.toMeasure) ∧
      Integrable (fun ω : Field N => (ω f)^2) ρ.toMeasure ∧
      Tendsto (fun i => ∫ x, (E i x f)^2 ∂μ.toMeasure) l (𝓝 (∫ ω, (ω f)^2 ∂ρ.toMeasure)) := by
  have hm := hl.2 2 (fun _ => f)
  simp only [mixedMoment, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
  have hc : Continuous (fun ω : Field N => (ω f)^2) := (continuous_eval_const f).pow 2
  refine ⟨fun i => ?_, hm.1, hm.2.2.congr fun i => ?_⟩
  · exact (integrable_map_measure hc.aestronglyMeasurable (hE i).aemeasurable).mp (hm.2.1 i)
  · exact integral_map (hE i).aemeasurable hc.aestronglyMeasurable

theorem tendsto_eval_mul_test {I : Type*} [Fintype I] (hE : ∀ i, Measurable (E i))
    (hl : HasFieldLimit l (fun i => μ.map (E i)) ρ) (h : IsNewtonField A ρ)
    (f : SpinTest N) (g : I → SpinTest N) (hpair : ∀ j, vectorPair A f (g j) = 0)
    {H : EuclideanSpace ℝ I → ℝ} (hH : Continuous H) (hH₁ : ∀ y, |H y| ≤ 1) :
    Tendsto (fun i => ∫ x, E i x f * H (WithLp.toLp 2 (fun j => E i x (g j))) ∂μ.toMeasure)
      l (𝓝 0) := by
  let X (ω : Field N) := ω f
  let Y (ω : Field N) := WithLp.toLp 2 (fun j => ω (g j))
  have hx : Continuous X := continuous_eval_const f
  have hy : Continuous Y := (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp
    (continuous_pi fun j => continuous_eval_const (g j))
  have hw : Tendsto (fun i => μ.map (fun x => (X (E i x), Y (E i x))))
      l (𝓝 ((ρ.map X).prod (ρ.map Y))) := by
    rw [← map_newton_eval_eq_prod h f g hpair]
    exact tendsto_map_field hE hl (hx.prodMk hy)
  obtain ⟨hi, hρ, ht⟩ := tendsto_eval_sq hE hl f
  let C := (∫ ω, (ω f)^2 ∂ρ.toMeasure) + 1
  have hC : (∫ ω, (ω f)^2 ∂ρ.toMeasure) < C := lt_add_one _
  refine tendsto_weak_test (C := C) (z := fun i x => Y (E i x)) (B := fun i x => X (E i x))
    (fun i => hy.measurable.comp (hE i)) (fun i => hx.measurable.comp (hE i))
    ?_ hw ?_ ?_ hH₁ hH
  · filter_upwards [ht.eventually (gt_mem_nhds hC)] with i hiC using ⟨hi i, hiC.le⟩
  · exact (integral_map hx.measurable.aemeasurable continuous_id.aestronglyMeasurable).trans
      (h.centered f)
  · exact (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
      hx.measurable.aemeasurable).mpr hρ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
