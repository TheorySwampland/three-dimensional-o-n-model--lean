module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Visit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A countable basis for visits to a law along a vanishing mesh.
The joint Hermite coordinates separate all weak limits. Subsequence
extraction then recovers the visiting filter from the coordinate laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

/-- A continuous injection into a space first countable at the observed
point detects visits if every sequence along the original filter admits
a convergent subsequence of observations. -/
theorem visit_eq_of_extract {ι X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → X} {Q : X}
    {π : X → Z} [(𝓝 (π Q)).IsCountablyGenerated] (hc : Continuous π)
    (hi : Function.Injective π)
    (he : ∀ a : ℕ → ι, Tendsto a atTop l →
      ∃ (k : ℕ → ℕ) (P : X), StrictMono k ∧ Tendsto (Y ∘ a ∘ k) atTop (𝓝 P)) :
    l ⊓ comap Y (𝓝 Q) = l ⊓ comap (π ∘ Y) (𝓝 (π Q)) := by
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · exact ((hc.tendsto Q).comp (tendsto_iff_comap.mpr inf_le_right)).le_comap
  · apply Tendsto.le_comap
    refine tendsto_of_subseq_tendsto fun a ha => ?_
    obtain ⟨ha', hπ⟩ := tendsto_inf.mp ha
    obtain ⟨k, P, hk, hP⟩ := he a ha'
    have hPQ : P = Q := hi (tendsto_nhds_unique ((hc.tendsto P).comp hP)
      ((tendsto_comap_iff.mp hπ).comp hk.tendsto_atTop))
    exact ⟨k, hPQ ▸ hP⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {a : ℕ → Spacing} {Q : FieldLaw 2}

/-- The filter of arbitrarily late visits to any law has a countable
basis. No countability assumption on neighborhoods in the strong dual
or its space of probability measures is needed. -/
theorem probe_visit_countablyGenerated (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a) (Q : FieldLaw 2) :
    (atTop ⊓ comap (fun i => law ν S (probeUnit ν S p) (a i)) (𝓝 Q)).IsCountablyGenerated := by
  have hc := ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  rw [visit_eq_of_extract hc]
  · infer_instance
  · exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
      (congrArg ProbabilityMeasure.toMeasure h)
  · intro b hb
    have hv : Vanishing (a ∘ b) := ha.comp hb
    obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp hv
    exact ⟨k, P, hk, hl.1⟩

/-- A sequence of late visits is exactly a sequence of indices going to
infinity on which the joint field limit is the given target. -/
theorem tendsto_probe_visit_iff (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a) {σ : ℕ → ℕ} :
    Tendsto σ atTop (atTop ⊓ comap (fun i => law ν S (probeUnit ν S p) (a i)) (𝓝 Q)) ↔
      Tendsto σ atTop atTop ∧
        HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a (σ j))) Q := by
  rw [tendsto_inf, tendsto_comap_iff]
  exact ⟨fun ⟨hσ, ht⟩ => ⟨hσ, probe_limit_of_tendsto hν hS hp
    (show Vanishing (a ∘ σ) from ha.comp hσ) ht⟩, fun ⟨hσ, hl⟩ => ⟨hσ, hl.1⟩⟩

/-- Convergence along the visiting filter includes every mixed moment.
Membership in the cluster set ensures integrability at the target even
for a mesh with no visits to a sufficiently small neighborhood. -/
theorem probe_visit_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a) (hQ : Q ∈ clusterLaws ν S p) :
    let Y := fun i => law ν S (probeUnit ν S p) (a i)
    HasFieldLimit (atTop ⊓ comap Y (𝓝 Q)) Y Q := by
  have := probe_visit_countablyGenerated hν hS hp ha Q
  obtain ⟨d, hd, ht⟩ := hQ
  have hl := probe_limit_of_tendsto hν hS hp hd ht
  refine ⟨tendsto_iff_comap.mpr inf_le_right, fun n f =>
    ⟨(hl.2 n f).1, fun j => integrable_law ν hS _ _ n f, tendsto_of_seq_tendsto ?_⟩⟩
  intro b hb
  obtain ⟨_, hy⟩ := (tendsto_probe_visit_iff hν hS hp ha).mp hb
  exact (hy.2 n f).2.2

/-- Drift estimates along probe visits may use the weak limit and all
mixed moments on each sequence, before uniformizing the constants. -/
theorem Drift.of_probe_visits {E : Type*} [NormedAddCommGroup E] {x : ℕ → E}
    {w ε : ℕ → ℝ} {f : E → E} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (h : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a (σ j))) Q →
      ∃ c > (0 : ℝ), ∃ b : ℝ, Drift (map σ atTop) x w ε f c b) :
    ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ),
      Drift (atTop ⊓ comap (fun i => law ν S (probeUnit ν S p) (a i)) (𝓝 Q)) x w ε f c b := by
  have := probe_visit_countablyGenerated hν hS hp ha Q
  apply Drift.of_sequences
  intro σ hσ
  obtain ⟨hσ', hy⟩ := (tendsto_probe_visit_iff hν hS hp ha).mp hσ
  exact h σ hσ' hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
