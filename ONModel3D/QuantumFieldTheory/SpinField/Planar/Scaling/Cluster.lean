module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Each probe cluster law is nonzero and has unit second moment.
The comparison with a competing law starts from weak convergence alone. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η ξ : FieldLaw 2}

theorem IsPositiveMultiple.symm (h : IsPositiveMultiple η μ) : IsPositiveMultiple μ η := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨⟨c.val⁻¹, inv_pos.mpr c.property⟩, ?_⟩
  rw [map_smul_map_smul, inv_mul_cancel₀ c.property.ne']
  simp only [one_smul]
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id.symm

theorem IsPositiveMultiple.trans (h : IsPositiveMultiple η μ) (h' : IsPositiveMultiple μ ξ) :
    IsPositiveMultiple η ξ := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨⟨c.val * b.val, mul_pos c.property b.property⟩, map_smul_map_smul _ _ _⟩

theorem IsPositiveMultiple.eq_of_unit (h : IsPositiveMultiple η μ) {f : SpinTest 2}
    (he : (∫ ω, (ω f) ^ 2 ∂η.toMeasure) = 1)
    (hm : (∫ ω, (ω f) ^ 2 ∂μ.toMeasure) = 1) : η = μ := by
  obtain ⟨c, rfl⟩ := h
  rw [second_map_smul, hm, mul_one] at he
  have hc : c.val = 1 := (Real.sqrt_sq c.property.le).symm.trans
    ((congrArg Real.sqrt he).trans Real.sqrt_one)
  simp only [hc, one_smul]
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id

theorem cluster_nonempty (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : (clusterLaws ν S p).Nonempty := by
  obtain ⟨a, ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  have hv : Vanishing a := tendsto_spacing_zero.comp ha
  obtain ⟨k, μ, hk, hl, _⟩ := probe_extract hν hS hp hv
  exact ⟨μ, a ∘ k, hv.subseq hk, hl.1⟩

/-- A weak cluster point already inherits all the normalizations of a
joint moment limit, by re-extracting along its witnessing sequence. -/
theorem cluster_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) :
    IsNondegenerate μ ∧ (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1 := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨a, ha, hl⟩ := hμ
  obtain ⟨k, ρ, hk, ht, hn⟩ := probe_extract hν hS hp ha
  have he : ρ = μ := tendsto_nhds_unique ht.1 (hl.comp hk.tendsto_atTop)
  exact he ▸ hn

theorem cluster_competes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) : IsCompetingLimit ν S μ :=
  ⟨law_ne_zero_of_second (cluster_unit hν hS hp hμ).2, probeUnit ν S p, hμ⟩

/-- Compare the units on this very sequence, with no regularity assumption
on the competitor as a function of spacing. -/
theorem ratio_on_mesh (hS : IsRawField S) (hb : ∀ᶠ a in atBot, 0 < probeNorm ν S p a)
    {a : ℕ → Spacing} {w : Spacing → Spacing} (ha : Vanishing a)
    (hw : Tendsto (fun j => law ν S w (a j)) atTop (𝓝 η))
    (hn : η.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ))
    (hv : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1) :
    ∃ c : Spacing, Tendsto (fun j => (w (a j)).val * probeNorm ν S p (a j)) atTop (𝓝 c.val) ∧
      (∀ b : Spacing, η = μ.map (fun ω => b.val • ω) ↔ b = c) := by
  refine ratio_limit hw hl hn hv ?_
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually hb] with j hj
  exact ⟨mul_pos (w (a j)).property hj, law_change_probe ν hS w hj⟩

theorem multiple_on_mesh (hS : IsRawField S) (hb : ∀ᶠ a in atBot, 0 < probeNorm ν S p a)
    {a : ℕ → Spacing} {w : Spacing → Spacing} (ha : Vanishing a)
    (hw : Tendsto (fun j => law ν S w (a j)) atTop (𝓝 η))
    (hn : η.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ))
    (hv : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1) :
    IsPositiveMultiple η μ := by
  obtain ⟨c, _, hc⟩ := ratio_on_mesh hS hb ha hw hn hl hv
  exact ⟨c, (hc c).mpr rfl⟩

/-- Every competing limit lies on a positive ray through a cluster point. -/
theorem competing_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hη : IsCompetingLimit ν S η) :
    ∃ μ ∈ clusterLaws ν S p, IsPositiveMultiple η μ := by
  obtain ⟨hn, w, a, ha, hw⟩ := hη
  obtain ⟨k, μ, hk, hl, _, hv⟩ := probe_extract hν hS hp ha
  have hs := ha.subseq hk
  exact ⟨μ, ⟨a ∘ k, hs, hl.1⟩, multiple_on_mesh hS (probe_pos hν hS hp) hs
    (w := w) (hw.comp hk.tendsto_atTop) hn hl.1 hv⟩

/-- A common reference law fixes all normalized cluster laws at once. -/
theorem subsingleton_of_reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (href : ∀ μ ∈ clusterLaws ν S p, IsPositiveMultiple μ η) :
    (clusterLaws ν S p).Subsingleton := by
  intro μ hμ ξ hξ
  exact ((href μ hμ).trans (href ξ hξ).symm).eq_of_unit
    (cluster_unit hν hS hp hμ).2 (cluster_unit hν hS hp hξ).2

theorem subsingleton_of_full (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hfull : HasFullLimit ν S) : (clusterLaws ν S p).Subsingleton := by
  obtain ⟨z, η, hz, hn⟩ := hfull
  refine subsingleton_of_reference (η := η) hν hS hp fun μ hμ => ?_
  have hv := (cluster_unit hν hS hp hμ).2
  obtain ⟨a, ha, hl⟩ := hμ
  exact (multiple_on_mesh hS (probe_pos hν hS hp) ha (w := z)
    (hz.comp (Ratio.tendsto_atBot_of_vanishing ha)) hn hl hv).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
