module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dobrushin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Temperature
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroRadius

/-! Consequences for the phase diagram and the free-box limit. The high
temperature interval alone does not rule out an empty ordering set, whose
real infimum would be zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem zero_high_temperature (N : ℕ+) (hβ : |β| ≤ 1/1000) :
    spontaneousMagnetization N β = 0 :=
  spontaneousMagnetization_zero_of_stationary_unique
    (unique_stationary_of_unique (unique_gibbs_high_temperature N hβ))

theorem continuousAt_high_temperature (N : ℕ+) (hβ : |β| ≤ 1/1000) :
    ContinuousAt (spontaneousMagnetization N) β :=
  continuousAt_of_spontaneousMagnetization_zero (zero_high_temperature N hβ)

theorem classify_high_temperature (N : ℕ+) (hβ : |β| ≤ 1/1000) :
    ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase :=
  classify_of_unique (unique_gibbs_high_temperature N hβ)

theorem exists_unique_free_high_temperature (N : ℕ+) (hβ : |β| ≤ 1/1000) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState β ν := by
  obtain ⟨ν,hν⟩ := exists_gibbs N β
  have hf := free_of_unique (β := β) (ν := ν)
    (fun _ hμ => unique_gibbs_high_temperature N hβ hμ hν)
  exact ⟨ν,hf,fun _ hμ => free_unique hμ hf⟩

theorem high_temperature_lt_of_ordered (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) : 1/1000 < β := by
  by_contra! h
  exact hm.ne' (zero_high_temperature N (by rwa [abs_of_pos hβ]))

theorem criticalBeta_lower_bound
    (ho : ∃ β : ℝ, 0 < β ∧ 0 < spontaneousMagnetization N β) :
    1/1000 ≤ criticalBeta N := by
  rw [criticalBeta_eq_sInf]
  exact le_csInf ho fun _ h => (high_temperature_lt_of_ordered h.1 h.2).le

theorem criticalBeta_pos_iff_ordered (N : ℕ+) :
    0 < criticalBeta N ↔ ∃ β : ℝ, 0 < β ∧ 0 < spontaneousMagnetization N β := by
  refine ⟨fun h => ?_,fun h => lt_of_lt_of_le (by norm_num) (criticalBeta_lower_bound h)⟩
  by_contra hn
  have he : {β : ℝ | 0 < β ∧ 0 < spontaneousMagnetization N β} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun β hb => hn ⟨β,hb⟩
  rw [criticalBeta_eq_sInf, he, Real.sInf_empty] at h
  exact lt_irrefl _ h

/-- The exact phase statement now only needs information beyond the
explicit interval. The continuity requirement at the junction is automatic. -/
theorem phase_diagram_iff_above (N : ℕ+) :
    (0 < criticalBeta N ∧
      ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
        ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
          ClassifiesPhases β phase) ↔
    (∃ β : ℝ, 1/1000 < β ∧ 0 < spontaneousMagnetization N β) ∧
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi (1/1000)) ∧
    (∀ γ δ : ℝ, 1/1000 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ) ∧
    ∀ β : ℝ, 1/1000 < β →
      ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
        ClassifiesPhases β phase := by
  have hd : (0 : ℝ) < 1/1000 := by norm_num
  constructor
  · rintro ⟨hc,ht,h⟩
    obtain ⟨β,hβ,hm⟩ := (criticalBeta_pos_iff_ordered N).mp hc
    refine ⟨⟨β,high_temperature_lt_of_ordered hβ hm,hm⟩,
      ht.mono (Set.Ioi_subset_Ioi hd.le),?_,fun b hb => (h b (hd.trans hb)).2.2⟩
    intro γ δ hγ hδ hg
    exact ((h δ (hd.trans (hγ.trans hδ))).2.1).mpr
      ((((h γ (hd.trans hγ)).2.1).mp hg).trans hδ)
  · rintro ⟨⟨b,hb,hb'⟩,ht,hu,hp⟩
    have ho : ∃ β : ℝ, 0 < β ∧ 0 < spontaneousMagnetization N β := ⟨b,hd.trans hb,hb'⟩
    have hc := (criticalBeta_pos_iff_ordered N).mpr ho
    have hh : ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) := by
      intro β hβ
      rcases le_or_gt β (1/1000) with he | he
      · exact (continuousAt_high_temperature N
          (by rwa [abs_of_pos (show 0 < β from hβ)])).continuousWithinAt
      · exact (ht.continuousAt (lt_mem_nhds he)).continuousWithinAt
    have hz := zero_at_critical_of_continuous hc (hh.continuousAt (lt_mem_nhds hc))
    refine ⟨hc,hh,fun β hβ => ⟨spontaneousMagnetization_mem_Icc N β,
      ordered_interval ho hz (fun γ δ hγ hδ h =>
        hu γ δ (high_temperature_lt_of_ordered hγ h) hδ h) hβ,?_⟩⟩
    rcases le_or_gt β (1/1000) with he | he
    · exact classify_high_temperature N (by rwa [abs_of_pos hβ])
    · exact hp β he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
