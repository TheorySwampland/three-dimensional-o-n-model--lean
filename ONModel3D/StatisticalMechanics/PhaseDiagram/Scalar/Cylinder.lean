module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite alphabet cylinder weights, continuity/scalar-phase §1.3 and (5).
The pointwise projection identity uses only the sum of the weights. Positivity
is required after integration to construct the finite marginal laws. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory
open scoped Classical

variable {X ι α : Type} [TopologicalSpace X] [Fintype α]

theorem cylinder_sum (w : ι → α → C(X, ℝ)) (hw : ∀ i x, ∑ a, w i a x = 1)
    {T S : Finset ι} (h : T ⊆ S) (r : ↥T → α) (x : X) :
    (∑ a : ↥S → α with Finset.restrict₂ (π := fun _ => α) h a = r,
      ∏ i : ↥S, w i.val (a i) x) = ∏ i : ↥T, w i.val (r i) x := by
  let W (i : ↥S) (a : α) := if hi : i.val ∈ T then
    (if a = r ⟨i.val,hi⟩ then w i.val a x else 0) else w i.val a x
  have hall (a : ↥S → α) : (∏ i : ↥S, W i (a i)) =
      if Finset.restrict₂ (π := fun _ => α) h a = r then
        (∏ i : ↥S, w i.val (a i) x) else 0 := by
    split
    · rename_i ha
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i.val ∈ T
      · have he : a i = r ⟨i.val,hi⟩ := congrFun ha ⟨i.val,hi⟩
        simp [W,hi,he]
      · simp [W,hi]
    · rename_i ha
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
      let i : ↥S := ⟨j.val,h j.property⟩
      have he : a i ≠ r j := hj
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [W,i,j.property, show a ⟨j.val,h j.property⟩ ≠ r j from he]
  rw [Finset.sum_filter]
  simp_rw [← hall]
  rw [← Fintype.prod_sum (κ := fun _ : ↥S => α) W]
  let inc : ↥T → ↥S := fun j => ⟨j.val,h j.property⟩
  symm
  refine Finset.prod_of_injOn inc
    (fun _ _ _ _ he => Subtype.ext (congrArg (fun i : ↥S => i.val) he))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i _ hn
    have hi : i.val ∉ T := fun hi => hn ⟨⟨i.val,hi⟩,Finset.mem_univ _,rfl⟩
    simp [W,hi,hw]
  · intro j _
    simp [W,inc,j.property]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem exists_cylinder (μ : Measure X) [IsProbabilityMeasure μ] (w : ι → α → C(X, ℝ))
    (hw : ∀ i x, ∑ a, w i a x = 1)
    (hp : ∀ (S : Finset ι) (a : ↥S → α), 0 ≤ ∫ x, ∏ i : ↥S, w i.val (a i) x ∂μ) :
    ∃ ν : ProbabilityMeasure (ι → α), ∀ (S : Finset ι) (a : ↥S → α),
      ν.toMeasure.real {ω | ∀ i : ↥S, ω i.val = a i} = ∫ x, ∏ i : ↥S, w i.val (a i) x ∂μ := by
  let p (S : Finset ι) (a : ↥S → α) := ∫ x, ∏ i : ↥S, w i.val (a i) x ∂μ
  let P (S : Finset ι) : Measure (↥S → α) :=
    Measure.sum fun a => ENNReal.ofReal (p S a) • Measure.dirac a
  have hint (S : Finset ι) (a : ↥S → α) :
      Integrable (fun x => ∏ i : ↥S, w i.val (a i) x) μ :=
    (continuous_finsetProd _ fun i _ => (w i.val (a i)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hP (S : Finset ι) (E : Set (↥S → α)) :
      P S E = ENNReal.ofReal (∑ a : ↥S → α with a ∈ E, p S a) := by
    have hm : MeasurableSet E := (Set.to_countable E).measurableSet
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => hp S a)]
    simp [P, p, Measure.dirac_apply' _ hm, Set.indicator_apply, Finset.sum_filter]
  have hsing (S : Finset ι) (a : ↥S → α) : P S {a} = ENNReal.ofReal (p S a) := by
    rw [hP]
    simp [Finset.sum_filter]
  have hproject : IsProjectiveMeasureFamily (α := fun _ : ι => α) P := by
    intro S T h
    apply Measure.ext_of_singleton
    intro r
    rw [hsing, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hP]
    apply congrArg ENNReal.ofReal
    unfold p
    rw [← integral_finsetSum _ (fun a _ => hint S a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using (cylinder_sum w hw h r x).symm
  have hprob : ∀ S, IsProbabilityMeasure (P S) := by
    intro S
    constructor
    rw [hproject.measure_univ_eq S ∅, hP]
    simp [p]
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  let ν : ProbabilityMeasure (ι → α) := ⟨projectiveLimit _ hproject, inferInstance⟩
  have hmap : IsProjectiveLimit (α := fun _ : ι => α) ν.toMeasure P :=
    isProjectiveLimit_projectiveLimit hproject
  refine ⟨ν, fun S a => ?_⟩
  have he : {ω : ι → α | ∀ i : ↥S, ω i.val = a i} =
      S.restrict (π := fun _ : ι => α) ⁻¹' {a} := by
    ext ω
    exact funext_iff.symm
  rw [he, measureReal_def, ← Measure.map_apply S.measurable_restrict (measurableSet_singleton a),
    hmap S, hsing, ENNReal.toReal_ofReal (hp S a)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
