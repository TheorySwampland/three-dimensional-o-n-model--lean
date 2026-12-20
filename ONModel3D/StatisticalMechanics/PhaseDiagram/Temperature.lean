module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Classification

/-! Pass between continuity of the bulk magnetization and stability of
ergodic phases at positive inverse temperatures. Isolate the separate
order-theoretic step excluding a return to zero magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Compactness turns closedness of the ergodic graph and equality of lengths
into lower semicontinuity. Upper semicontinuity holds unconditionally. -/
theorem continuousOn_of_closed_ergodic
    (hl : ∀ β : ℝ, 0 < β → ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν → ‖magnetization ν‖ = spontaneousMagnetization N β)
    (hc : IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState p.1.val p.2}) :
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_lower_upperSemicontinuous]
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr ?_,
    (upperSemicontinuous_spontaneousMagnetization N).comp continuous_subtypeVal⟩
  intro c
  let K := {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
    IsErgodicGibbsState p.1.val p.2} ∩ {p | ‖magnetization p.2‖ ≤ c}
  have hk : IsClosed K := hc.inter
    (isClosed_le ((continuous_magnetization N).comp continuous_snd).norm continuous_const)
  have he : (Set.Ioi (0 : ℝ)).domRestrict (spontaneousMagnetization N) ⁻¹' Set.Iic c =
      Prod.fst '' K := by
    ext b
    constructor
    · intro h
      obtain ⟨μ,hμ⟩ := exists_ergodic_gibbs N b.val
      exact ⟨(b,μ),⟨hμ,(hl b.val b.property μ hμ).trans_le h⟩,rfl⟩
    · rintro ⟨⟨b,μ⟩,⟨hμ,he⟩,rfl⟩
      exact (hl b.val b.property μ hμ).symm.trans_le he
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hk

theorem ergodic_iff_maximal_of_classification
    (hc : ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    IsErgodicGibbsState β ν ↔ ‖magnetization ν‖ = spontaneousMagnetization N β := by
  obtain ⟨hl,hu,_⟩ := (classification_iff N β).mp hc
  refine ⟨hl ν,fun hm => ?_⟩
  let v : MagnetizationSphere N β :=
    ⟨magnetization ν, by rw [Metric.mem_sphere, dist_zero_right, hm]⟩
  obtain ⟨μ,hμ,he⟩ := exists_ergodic_with_mean v
  have huniq := stationary_unique_at_mean_of_ergodic v
    (fun _ h₁ _ h₂ => hu _ _ h₁.1 h₂.1 (h₁.2.trans h₂.2.symm))
  have heq : μ = ν := huniq ⟨hμ.2.1,hμ.1,he⟩ ⟨ht,hg,rfl⟩
  exact heq ▸ hμ

theorem closed_ergodic_iff_continuousOn
    (hcl : ∀ β : ℝ, 0 < β →
      ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
        ClassifiesPhases β phase) :
    IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState p.1.val p.2} ↔
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) := by
  refine ⟨continuousOn_of_closed_ergodic
    (fun b hb => ((classification_iff N b).mp (hcl b hb)).1),fun hc => ?_⟩
  let K := {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant p.2 ∧ IsGibbsState p.1.val p.2}
  have hk : IsClosed K := (isClosed_stationary_gibbs_graph N).preimage
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have he : {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState p.1.val p.2} =
      K ∩ {p | ‖magnetization p.2‖ = spontaneousMagnetization N p.1.val} := by
    ext ⟨b,μ⟩
    have h := hcl b.val b.property
    exact ⟨fun hμ => ⟨⟨hμ.2.1,hμ.1⟩,((classification_iff N _).mp h).1 μ hμ⟩,
      fun he => (ergodic_iff_maximal_of_classification h he.1.1 he.1.2).mpr he.2⟩
  rw [he]
  exact hk.inter (isClosed_eq ((continuous_magnetization N).comp continuous_snd).norm
    ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_fst))

theorem criticalBeta_pos_of_bounds
    (hsmall : ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → β < δ → spontaneousMagnetization N β = 0)
    (hlarge : ∃ β : ℝ, 0 < β ∧ 0 < spontaneousMagnetization N β) :
    0 < criticalBeta N := by
  obtain ⟨δ,hδ,h⟩ := hsmall
  rw [criticalBeta_eq_sInf]
  apply hδ.trans_le
  refine le_csInf ?_ ?_
  · exact hlarge
  rintro β ⟨hβ,hb⟩
  exact le_of_not_gt fun hlt => hb.ne' (h β hβ hlt)

/-- Continuity at the onset suffices to exclude order at the onset itself. -/
theorem zero_at_critical_of_continuous (hc : 0 < criticalBeta N)
    (ht : ContinuousAt (spontaneousMagnetization N) (criticalBeta N)) :
    spontaneousMagnetization N (criticalBeta N) = 0 := by
  have h : criticalBeta N ∈ closure (Set.Ioo 0 (criticalBeta N)) := by
    rw [closure_Ioo hc.ne]
    exact ⟨hc.le,le_rfl⟩
  have hm := (ht.continuousWithinAt).mem_closure_image h
  exact (closure_minimal (t := ({0} : Set ℝ)) (by
    rintro _ ⟨β,⟨hβ,hlt⟩,rfl⟩
    exact spontaneousMagnetization_zero_of_lt hβ hlt) isClosed_singleton) hm

/-- Only the positivity set, not the magnetization function, needs to be
upward closed to obtain the exact ordered interval. -/
theorem ordered_interval
    (hlarge : ∃ γ : ℝ, 0 < γ ∧ 0 < spontaneousMagnetization N γ)
    (hc : spontaneousMagnetization N (criticalBeta N) = 0)
    (hup : ∀ γ δ : ℝ, 0 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ)
    (hβ : 0 < β) : 0 < spontaneousMagnetization N β ↔ criticalBeta N < β := by
  constructor
  · intro h
    exact (criticalBeta_le_of_pos hβ h).lt_of_ne (fun he => h.ne' (he ▸ hc))
  · intro h
    rw [criticalBeta_eq_sInf] at h
    obtain ⟨γ,⟨hγ,hm⟩,hlt⟩ := exists_lt_of_csInf_lt
      (show {t : ℝ | 0 < t ∧ 0 < spontaneousMagnetization N t}.Nonempty from hlarge) h
    exact hup γ β hγ hlt hm

/-- The exact phase-diagram statement, with compactness, regularity and
mixture arguments removed from the list of remaining inputs. -/
theorem phase_diagram_iff (N : ℕ+) :
    (0 < criticalBeta N ∧
      ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
        ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
          ClassifiesPhases β phase) ↔
    (∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → β < δ → spontaneousMagnetization N β = 0) ∧
    (∃ β : ℝ, 0 < β ∧ 0 < spontaneousMagnetization N β) ∧
    (∀ γ δ : ℝ, 0 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ) ∧
    IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState p.1.val p.2} ∧
    ∀ β : ℝ, 0 < β →
      (∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
        ‖magnetization ν‖ = spontaneousMagnetization N β) ∧
      (∀ ν μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
        IsErgodicGibbsState β μ → magnetization ν = magnetization μ → ν = μ) ∧
      (∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
        IsPureGibbsState β ν) := by
  constructor
  · rintro ⟨hc,ht,h⟩
    have hcl := fun b hb => (h b hb).2.2
    refine ⟨⟨criticalBeta N,hc,fun _ hb hlt => spontaneousMagnetization_zero_of_lt hb hlt⟩,
      ?_,?_,(closed_ergodic_iff_continuousOn hcl).mpr ht,
      fun b hb => (classification_iff N b).mp (hcl b hb)⟩
    · have hu : criticalBeta N < criticalBeta N + 1 := lt_add_one _
      exact ⟨_,hc.trans hu,((h _ (hc.trans hu)).2.1).mpr hu⟩
    · intro γ δ hγ hlt hm
      exact ((h δ (hγ.trans hlt)).2.1).mpr ((((h γ hγ).2.1).mp hm).trans hlt)
  · rintro ⟨hs,hl,hup,hc,h⟩
    have hpos := criticalBeta_pos_of_bounds hs hl
    have ht := continuousOn_of_closed_ergodic (fun b hb => (h b hb).1) hc
    have hz := zero_at_critical_of_continuous hpos (ht.continuousAt (lt_mem_nhds hpos))
    exact ⟨hpos,ht,fun β hβ => ⟨spontaneousMagnetization_mem_Icc N β,
      ordered_interval hl hz hup hβ,(classification_iff N β).mpr (h β hβ)⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
