module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Cylinder
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Finite source measures in scalar-phase/README.md (5).
Their total mass may vanish. Extend the finite marginals directly so the
normalization remains the one used for the sourceless law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory
open scoped Classical

variable {ι α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem exists_cylinder_mass (p : ∀ S : Finset ι, (↥S → α) → ℝ)
    (hp : ∀ S a, 0 ≤ p S a)
    (hc : ∀ {T S : Finset ι} (h : T ⊆ S) (r : ↥T → α),
      (∑ a : ↥S → α with Finset.restrict₂ (π := fun _ => α) h a = r, p S a) = p T r) :
    ∃ ν : Measure (ι → α), IsFiniteMeasure ν ∧ ∀ (S : Finset ι) (a : ↥S → α),
      ν.real {ω | ∀ i : ↥S, ω i.val = a i} = p S a := by
  let P (S : Finset ι) : Measure (↥S → α) :=
    Measure.sum fun a => ENNReal.ofReal (p S a) • Measure.dirac a
  have hP (S : Finset ι) (E : Set (↥S → α)) :
      P S E = ENNReal.ofReal (∑ a : ↥S → α with a ∈ E, p S a) := by
    have hm : MeasurableSet E := (Set.to_countable E).measurableSet
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => hp S a)]
    simp [P, Measure.dirac_apply' _ hm, Set.indicator_apply, Finset.sum_filter]
  have hsing (S : Finset ι) (a : ↥S → α) : P S {a} = ENNReal.ofReal (p S a) := by
    rw [hP]
    simp [Finset.sum_filter]
  have hproject : IsProjectiveMeasureFamily (α := fun _ : ι => α) P := by
    intro S T h
    apply Measure.ext_of_singleton
    intro r
    rw [hsing, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hP]
    apply congrArg ENNReal.ofReal
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using (hc h r).symm
  have hfinite : ∀ S, IsFiniteMeasure (P S) := by
    intro S
    constructor
    rw [hP]
    exact ENNReal.ofReal_lt_top
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  refine ⟨projectiveLimit _ hproject, inferInstance, fun S a => ?_⟩
  have he : {ω : ι → α | ∀ i : ↥S, ω i.val = a i} =
      S.restrict (π := fun _ : ι => α) ⁻¹' {a} := by
    ext ω
    exact funext_iff.symm
  rw [he, measureReal_def, ← Measure.map_apply S.measurable_restrict (measurableSet_singleton a),
    isProjectiveLimit_projectiveLimit hproject S, hsing, ENNReal.toReal_ofReal (hp S a)]

theorem exists_cylinder_source {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (w : ι → α → C(X,ℝ)) (F : C(X,ℝ)) (hw : ∀ i x, ∑ a, w i a x = 1)
    (hp : ∀ (S : Finset ι) (a : ↥S → α), 0 ≤ ∫ x, F x * ∏ i : ↥S, w i.val (a i) x ∂μ) :
    ∃ ν : Measure (ι → α), IsFiniteMeasure ν ∧ ∀ (S : Finset ι) (a : ↥S → α),
      ν.real {ω | ∀ i : ↥S, ω i.val = a i} = ∫ x, F x * ∏ i : ↥S, w i.val (a i) x ∂μ := by
  refine exists_cylinder_mass (fun S a => ∫ x, F x * ∏ i : ↥S, w i.val (a i) x ∂μ) hp ?_
  intro T S h r
  have hint (a : ↥S → α) : Integrable (fun x => F x * ∏ i : ↥S, w i.val (a i) x) μ := by
    have ht : Continuous (fun x => F x * ∏ i : ↥S, w i.val (a i) x) :=
      F.continuous.mul (continuous_finsetProd _ fun i _ => (w i.val (a i)).continuous)
    exact ht.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun a _ => hint a)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← Finset.mul_sum, cylinder_sum w hw h r x]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
