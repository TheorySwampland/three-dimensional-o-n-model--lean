module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Limit
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Weak compactness for pairs whose marginals vary along convergent sequences.
The common compact set for the pairs is a product of two marginal compact sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Filter Transport
open scoped Topology ENNReal

variable {A : Type*} [MetricSpace A] [ProperSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ ν : ℕ → ProbabilityMeasure A} {p q : ProbabilityMeasure A}
  {π : ℕ → ProbabilityMeasure (A × A)}

private theorem common_compact (hm : Tendsto μ atTop (𝓝 p)) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set A, IsCompact K ∧ ∀ n, (μ n : Measure A) Kᶜ ≤ ε := by
  have ht := isTightMeasureSet_of_isCompact_closure hm.isCompact_insert_range.closure
  obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε he
  exact ⟨K, hK, fun n => h _ ⟨μ n, mem_insert_of_mem _ (mem_range_self n), rfl⟩⟩

theorem compact_pair_range (hm : Tendsto μ atTop (𝓝 p)) (hn : Tendsto ν atTop (𝓝 q))
    (hp : ∀ n, IsPlan (μ n).toMeasure (ν n).toMeasure (π n).toMeasure) : IsCompact (closure (range π)) := by
  refine isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε he => ?_)
  obtain ⟨K, hK, hμ⟩ := common_compact hm (ENNReal.half_pos he.ne')
  obtain ⟨L, hL, hν⟩ := common_compact hn (ENNReal.half_pos he.ne')
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have hf : (π n : Measure (A × A)) (Prod.fst ⁻¹' Kᶜ) ≤ ε / 2 := by
    rw [← Measure.map_apply measurable_fst hK.measurableSet.compl, (hp n).fst]
    exact hμ n
  have hs : (π n : Measure (A × A)) (Prod.snd ⁻¹' Lᶜ) ≤ ε / 2 := by
    rw [← Measure.map_apply measurable_snd hL.measurableSet.compl, (hp n).snd]
    exact hν n
  have hu : (K ×ˢ L)ᶜ ⊆ Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
    intro z hz
    exact not_and_or.mp hz
  exact (measure_mono hu).trans ((measure_union_le _ _).trans
    ((add_le_add hf hs).trans_eq (ENNReal.add_halves ε)))

/-- Joint limit with both prescribed marginals. -/
theorem exists_plan_limit (hm : Tendsto μ atTop (𝓝 p)) (hn : Tendsto ν atTop (𝓝 q))
    (hp : ∀ n, IsPlan (μ n).toMeasure (ν n).toMeasure (π n).toMeasure) :
    ∃ ρ : ProbabilityMeasure (A × A), IsPlan p.toMeasure q.toMeasure ρ.toMeasure ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (π ∘ φ) atTop (𝓝 ρ) := by
  obtain ⟨ρ, _, φ, hφ, ht⟩ := (compact_pair_range hm hn hp).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  refine ⟨ρ, ⟨?_, ?_⟩, φ, hφ, ht⟩
  · have h := (ProbabilityMeasure.continuous_map (continuous_fst (X := A) (Y := A))).continuousAt
      |>.tendsto.comp ht
    have he : (fun n => ((π ∘ φ) n).map Prod.fst) = μ ∘ φ :=
      funext fun n => ProbabilityMeasure.toMeasure_injective (hp (φ n)).fst
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique h ((hm.comp hφ.tendsto_atTop).congr fun n => (congrFun he n).symm))
  · have h := (ProbabilityMeasure.continuous_map (continuous_snd (X := A) (Y := A))).continuousAt
      |>.tendsto.comp ht
    have he : (fun n => ((π ∘ φ) n).map Prod.snd) = ν ∘ φ :=
      funext fun n => ProbabilityMeasure.toMeasure_injective (hp (φ n)).snd
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique h ((hn.comp hφ.tendsto_atTop).congr fun n => (congrFun he n).symm))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
