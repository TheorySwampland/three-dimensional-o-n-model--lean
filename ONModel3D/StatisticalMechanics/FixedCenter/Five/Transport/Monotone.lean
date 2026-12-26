module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Fibre

/-! Coordinate-line monotonicity on all fibres, including fibres carrying more
than one point of the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {c : ℝ → ℝ}
  {φ ψ p q : (ι → ℝ) → ℝ} {a d : ι → ℝ} {μ ν : Measure (ι → ℝ)}
  {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "P" => ((ι → ℝ) × (ι → ℝ))

private theorem Dual.coordinate (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    (hbox : π.support ⊆ K ×ˢ K) {z z' : P} (hz : z ∈ π.support) (hz' : z' ∈ π.support)
    {i : ι} (he : ∀ j, j ≠ i → z.1 j = z'.1 j ∨ z.2 j = z'.2 j)
    (hx : z.1 i < z'.1 i) (hy : z'.2 i < z.2 i) : False := by
  have hlt : cost c (z.1, z'.2) + cost c (z'.1, z.2) < cost c z + cost c z' := by
    unfold cost
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, hc.strict_swap hx hy⟩
    intro j _
    by_cases e : j = i
    · subst j
      exact (hc.strict_swap hx hy).le
    · apply hc.swap
      rcases he j e with he'|he' <;> simp [he']
  have h1 := h.le z.1 (hbox hz).1 z'.2 (hbox hz').2
  have h2 := h.le z'.1 (hbox hz').1 z.2 (hbox hz).2
  linarith only [h.eq_of_mem_support hc hz, h.eq_of_mem_support hc hz', hlt, h1, h2]

theorem Dual.endpoint_target [IsProbabilityMeasure μ]
    (h : Dual (Icc a d) (cost c) π φ ψ) (hc : Smooth c) (hπ : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) :
    Endpoint (Icc a d) (target π) := by
  classical
  have hK := hπ.isCompact_support hp hq isCompact_Icc
  have hs := hπ.support_subset hp hq isClosed_Icc
  have hm (x : ι → ℝ) (hx : x ∈ Icc a d) := target_mem hK
    (show x ∈ Prod.fst '' π.support from (hπ.support_fst hp hq).symm ▸ hx)
  refine ⟨measurable_target hK, ?_, ?_⟩
  · intro x hx
    constructor <;> intro i <;> obtain ⟨y, hy, e⟩ := hm x hx i <;> rw [← e]
    · exact (hs hy).2.1 i
    · exact (hs hy).2.2 i
  · intro x hx x' hx' i he hl
    rcases hl.eq_or_lt with h'|h'
    · have : x = x' := funext fun j => if hj : j = i then hj.symm ▸ h' else he j hj
      rw [this]
    obtain ⟨y, hy, e⟩ := hm x hx i
    obtain ⟨y', hy', e'⟩ := hm x' hx' i
    rw [← e, ← e']
    exact le_of_not_gt (h.coordinate hc hs hy hy' (i := i) (fun j hj => .inl (he j hj)) h')

theorem Dual.endpoint_source [IsProbabilityMeasure ν]
    (h : Dual (Icc a d) (cost c) π φ ψ) (hc : Smooth c) (hπ : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) :
    Endpoint (Icc a d) (source π) := by
  classical
  have hK := hπ.isCompact_support hp hq isCompact_Icc
  have hs := hπ.support_subset hp hq isClosed_Icc
  have hm (x : ι → ℝ) (hx : x ∈ Icc a d) := source_mem hK
    (show x ∈ Prod.snd '' π.support from (hπ.support_snd hp hq).symm ▸ hx)
  refine ⟨measurable_source hK, ?_, ?_⟩
  · intro x hx
    constructor <;> intro i <;> obtain ⟨y, hy, e⟩ := hm x hx i <;> rw [← e]
    · exact (hs hy).1.1 i
    · exact (hs hy).1.2 i
  · intro x hx x' hx' i he hl
    rcases hl.eq_or_lt with h'|h'
    · have : x = x' := funext fun j => if hj : j = i then hj.symm ▸ h' else he j hj
      rw [this]
    obtain ⟨y, hy, e⟩ := hm x hx i
    obtain ⟨y', hy', e'⟩ := hm x' hx' i
    rw [← e, ← e']
    exact le_of_not_gt fun hlt => h.coordinate hc hs hy' hy (i := i)
      (fun j hj => .inr (he j hj).symm) hlt h'

theorem IsPlan.target_le [IsProbabilityMeasure μ] (hπ : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (h : ∀ᵐ z ∂π, z.2 ≤ z.1) {x : ι → ℝ} (hx : x ∈ Icc a d) : target π x ≤ x := by
  have hs : π.support ⊆ {z | z.2 ≤ z.1} :=
    Measure.support_subset_of_isClosed (isClosed_le continuous_snd continuous_fst) h
  intro i
  rw [← hπ.support_fst hp hq] at hx
  obtain ⟨y, hy, e⟩ := target_mem (hπ.isCompact_support hp hq isCompact_Icc) hx i
  rw [← e]
  exact hs hy i

theorem IsPlan.le_source [IsProbabilityMeasure ν] (hπ : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (h : ∀ᵐ z ∂π, z.2 ≤ z.1) {y : ι → ℝ} (hy : y ∈ Icc a d) : y ≤ source π y := by
  have hs : π.support ⊆ {z | z.2 ≤ z.1} :=
    Measure.support_subset_of_isClosed (isClosed_le continuous_snd continuous_fst) h
  intro i
  rw [← hπ.support_snd hp hq] at hy
  obtain ⟨x, hx, e⟩ := source_mem (hπ.isCompact_support hp hq isCompact_Icc) hy i
  rw [← e]
  exact hs hx i

variable [DecidableEq ι]

theorem Regular.map_target (h : Regular K c π) (hπ : IsPlan μ ν π) :
    μ.map (fun x => (x, Transport.target π x)) = π := by
  erw [← hπ.fst, Measure.map_map (measurable_id.prodMk h.target.measurable) measurable_fst]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h.ae] with z hz
  exact Prod.ext rfl hz.1

theorem Regular.map_source (h : Regular K c π) (hπ : IsPlan μ ν π) :
    ν.map (fun y => (Transport.source π y, y)) = π := by
  erw [← hπ.snd, Measure.map_map (h.source.measurable.prodMk measurable_id) measurable_snd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h.ae] with z hz
  exact Prod.ext hz.2.1 rfl

theorem Regular.ae_target (h : Regular K c π) (hπ : IsPlan μ ν π)
    {R : P → Prop} (hr : ∀ᵐ z ∂π, R z) : ∀ᵐ x ∂μ, R (x, Transport.target π x) := by
  rw [← h.map_target hπ] at hr
  exact ae_of_ae_map (measurable_id.prodMk h.target.measurable).aemeasurable hr

theorem Regular.ae_source (h : Regular K c π) (hπ : IsPlan μ ν π)
    {R : P → Prop} (hr : ∀ᵐ z ∂π, R z) : ∀ᵐ y ∂ν, R (Transport.source π y, y) := by
  rw [← h.map_source hπ] at hr
  exact ae_of_ae_map (h.source.measurable.prodMk measurable_id).aemeasurable hr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
