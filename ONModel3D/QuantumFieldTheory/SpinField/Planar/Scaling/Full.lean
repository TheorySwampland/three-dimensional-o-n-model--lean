module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster

/-! Upgrade uniqueness to convergence of every mixed moment on the full
filter. The coarse meshes enter the integrability clause as well. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2}

theorem full_of_subsingleton (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : (clusterLaws ν S p).Subsingleton) (hμ : μ ∈ clusterLaws ν S p) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ := by
  have hsub (a : ℕ → Spacing) (ha : Tendsto a atTop atBot) :
      ∃ k : ℕ → ℕ, HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a (k j))) μ := by
    have hv : Vanishing a := tendsto_spacing_zero.comp ha
    obtain ⟨k, ρ, hk, hl, _⟩ := probe_extract hν hS hp hv
    have he : ρ = μ := hs ⟨a ∘ k, hv.subseq hk, hl.1⟩ hμ
    exact ⟨k, he ▸ hl⟩
  refine ⟨tendsto_of_subseq_tendsto ?_, fun n f => ?_⟩
  · intro a ha
    obtain ⟨k, hl⟩ := hsub a ha
    exact ⟨k, hl.1⟩
  · obtain ⟨a, ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
    obtain ⟨_, hl⟩ := hsub a ha
    refine ⟨(hl.2 n f).1, fun b => integrable_law ν hS _ b n f, tendsto_of_subseq_tendsto ?_⟩
    intro b hb
    obtain ⟨k, ht⟩ := hsub b hb
    exact ⟨k, (ht.2 n f).2.2⟩

theorem full_iff_subsingleton (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : HasFullLimit ν S ↔ (clusterLaws ν S p).Subsingleton := by
  refine ⟨subsingleton_of_full hν hS hp, fun hs => ?_⟩
  obtain ⟨μ, hμ⟩ := cluster_nonempty hν hS hp
  exact ⟨probeUnit ν S p, μ, (full_of_subsingleton hν hS hp hs hμ).1,
    (cluster_competes hν hS hp hμ).1⟩

theorem full_probe_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hfull : HasFullLimit ν S) :
    ∃ μ : FieldLaw 2, HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ ∧
      IsNondegenerate μ ∧ (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1 := by
  obtain ⟨μ, hμ⟩ := cluster_nonempty hν hS hp
  exact ⟨μ, full_of_subsingleton hν hS hp (subsingleton_of_full hν hS hp hfull) hμ,
    cluster_unit hν hS hp hμ⟩

theorem competitors_multiple (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hfull : HasFullLimit ν S) (η ξ : FieldLaw 2)
    (hη : IsCompetingLimit ν S η) (hξ : IsCompetingLimit ν S ξ) :
    IsPositiveMultiple η ξ := by
  obtain ⟨ρ, hρ, he⟩ := competing_cluster hν hS hp hη
  obtain ⟨τ, hτ, ht⟩ := competing_cluster hν hS hp hξ
  obtain rfl := subsingleton_of_full hν hS hp hfull hρ hτ
  exact he.trans ht.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
