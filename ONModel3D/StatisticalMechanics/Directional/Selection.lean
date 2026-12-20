module

public import ONModel3D.Definition
public import Mathlib.Probability.Kernel.Defs
import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.SetAlgebra

/-! A measurable limit of finite-window laws, with a fixed fallback on
records where convergence fails. See ising-ii/random.md, lines 112–114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped Topology ENNReal

variable {X : Type} [MeasurableSpace X] {N : ℕ+}

/-- Evaluation on a countable generating algebra separates probability laws. -/
private theorem weak_measurable {f : X → ProbabilityMeasure (SpinConfiguration N)}
    (hf : Measurable fun x => (f x).toMeasure) :
    @Measurable _ _ _ (borel (ProbabilityMeasure (SpinConfiguration N))) f := by
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (SpinConfiguration N))
  let : MeasurableSpace (ProbabilityMeasure (SpinConfiguration N)) := borel _
  let : BorelSpace (ProbabilityMeasure (SpinConfiguration N)) := ⟨rfl⟩
  have : StandardBorelSpace (ProbabilityMeasure (SpinConfiguration N)) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  let A := generateSetAlgebra (countableGeneratingSet (SpinConfiguration N))
  have hA : A.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  let : Countable A := hA.to_subtype
  have hg : generateFrom A = (inferInstance : MeasurableSpace (SpinConfiguration N)) :=
    generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  have hs (s : A) : MeasurableSet s.val := hg.le _ (measurableSet_generateFrom s.property)
  let e (p : ProbabilityMeasure (SpinConfiguration N)) (s : A) := p.toMeasure s.val
  have he : Measurable e := Measurable.of_eval fun s =>
    PhaseDiagram.measurable_event_of_continuous continuous_id _ (hs s)
  have hi : Function.Injective e := by
    intro p q hpq
    apply ProbabilityMeasure.toMeasure_injective
    exact ext_of_generate_finite A hg.symm
      (fun _ hu _ hv _ => isSetAlgebra_generateSetAlgebra.inter_mem hu hv)
      (fun s h => congrFun hpq ⟨s,h⟩) (by simp)
  exact (he.measurableEmbedding hi).measurable_comp_iff.mp
    (Measurable.of_eval fun s => (Measure.measurable_coe (hs s)).comp hf)

theorem exists_decoder (f : ℕ → X → ProbabilityMeasure (SpinConfiguration N))
    (hf : ∀ n, Measurable (f n)) (p : ProbabilityMeasure (SpinConfiguration N)) :
    ∃ K : Kernel X (SpinConfiguration N), IsMarkovKernel K ∧
      ∀ x, ∀ q : ProbabilityMeasure (SpinConfiguration N),
        Tendsto (fun n => f n x) atTop (𝓝 q) → K x = q.toMeasure := by
  classical
  have hf' (n : ℕ) : Measurable (fun x => (f n x).toMeasure) :=
    measurable_subtypeVal.comp (hf n)
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (SpinConfiguration N))
  let : MeasurableSpace (ProbabilityMeasure (SpinConfiguration N)) := borel _
  let : BorelSpace (ProbabilityMeasure (SpinConfiguration N)) := ⟨rfl⟩
  let S := {x | ∃ q, Tendsto (fun n => f n x) atTop (𝓝 q)}
  have hS : MeasurableSet S := measurableSet_exists_tendsto fun n => weak_measurable (hf' n)
  let g (n : ℕ) := S.piecewise (f n) (fun _ => p)
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.piecewise hS (weak_measurable (hf' n)) measurable_const
  have hl (x : X) : ∃ q, Tendsto (fun n => g n x) atTop (𝓝 q) := by
    by_cases hx : x ∈ S
    · simpa only [g, Set.piecewise_eq_of_mem S _ _ hx] using (show ∃ q,
        Tendsto (fun n => f n x) atTop (𝓝 q) from hx)
    · exact ⟨p, by simpa only [g, Set.piecewise_eq_of_notMem S _ _ hx] using
        (tendsto_const_nhds (x := p) (f := (atTop : Filter ℕ)))⟩
  choose L hL using hl
  have hm : Measurable L := measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr hL)
  have hK : Measurable fun x => (L x).toMeasure :=
    Measure.measurable_of_measurable_coe _ fun s hs =>
      (PhaseDiagram.measurable_event_of_continuous continuous_id s hs).comp hm
  refine ⟨⟨_, hK⟩, ⟨fun x => (L x).property⟩, ?_⟩
  intro x q hq
  have hx : x ∈ S := ⟨q, hq⟩
  have ht : Tendsto (fun n => g n x) atTop (𝓝 q) := by
    simpa only [g, Set.piecewise_eq_of_mem S _ _ hx] using hq
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (hL x) ht)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
