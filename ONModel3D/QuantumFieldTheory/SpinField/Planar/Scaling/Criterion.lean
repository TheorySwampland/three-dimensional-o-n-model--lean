module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Countable

/-! The full-mesh criterion in the probe unit, at the free susceptibility threshold. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.WightmanAxiom
open scoped Topology

/-- Countability of the normalized cluster set already forces a unique
limit. The same criterion can be expressed entirely in competing units. -/
theorem full_limit_iff (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest) (hp : p ≠ 0) :
    (∀ᶠ a in atBot, 0 < probeNorm ν S p a) ∧
    (clusterLaws ν S p).Nonempty ∧
    (HasFullLimit ν S ↔ (clusterLaws ν S p).Countable) ∧
    (HasFullLimit ν S ↔ ∃ μ, clusterLaws ν S p = {μ}) ∧
    (HasFullLimit ν S ↔ ∀ η ξ, IsCompetingLimit ν S η → IsCompetingLimit ν S ξ →
      IsPositiveMultiple η ξ) ∧
    ∀ Y, IsCompetingLimit ν S Y →
      (HasFullLimit ν S ↔ ∀ μ ∈ clusterLaws ν S p, IsPositiveMultiple μ Y) := by
  have hb := probe_pos hν hS hp
  have he := cluster_nonempty hν hS hp
  have hs := full_iff_subsingleton hν hS hp
  have hall := competitors_multiple hν hS hp
  refine ⟨hb, he, hs.trans ?_, hs.trans ?_, ⟨hall, fun h => hs.mpr ?_⟩, fun Y hY => ?_⟩
  · refine ⟨fun h => h.countable, fun h => cluster_subsingleton_of_countable ?_ ?_ h⟩
    · intro a ha
      obtain ⟨k, μ, hk, hl, _⟩ := probe_extract hν hS hp ha
      exact ⟨k, μ, hk, hl.1⟩
    · intro f g
      filter_upwards [hb] with a ha
      exact continuousAt_eval_law ν hS p f g ha
  · obtain ⟨μ, hμ⟩ := he
    refine ⟨fun h => ⟨μ, h.eq_singleton_of_mem hμ⟩, ?_⟩
    rintro ⟨ξ, hξ⟩
    rw [hξ]
    exact Set.subsingleton_singleton
  · obtain ⟨μ, hμ⟩ := he
    exact subsingleton_of_reference (η := μ) hν hS hp fun ξ hξ =>
      h ξ μ (cluster_competes hν hS hp hξ) (cluster_competes hν hS hp hμ)
  · exact ⟨fun h μ hμ => hall h μ Y (cluster_competes hν hS hp hμ) hY,
      fun h => hs.mpr (subsingleton_of_reference hν hS hp h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
