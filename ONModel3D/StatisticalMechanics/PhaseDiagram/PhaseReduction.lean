module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.LowTemperature
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Continuity

/-! The complete phase diagram is reduced to classification and the
absence of a return to zero magnetization. Neither continuity nor an
ordered-point hypothesis occurs on the right-hand side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+}

theorem continuousOn_of_classification
    (h : ∀ β : ℝ, 0 < β →
      ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
        ClassifiesPhases β phase) :
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) :=
  fun β hβ => (continuousAt_of_classification hβ (h β hβ)).continuousWithinAt

theorem zero_at_critical_of_length
    (h : ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState (criticalBeta N) ν →
        ‖magnetization ν‖ = spontaneousMagnetization N (criticalBeta N)) :
    spontaneousMagnetization N (criticalBeta N) = 0 :=
  zero_at_critical_of_continuous (criticalBeta_pos N)
    (continuousAt_of_maximal_length (criticalBeta_pos N) h)

theorem closed_ergodic_of_classification
    (h : ∀ β : ℝ, 0 < β →
      ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
        ClassifiesPhases β phase) :
    IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState p.1.val p.2} :=
  (closed_ergodic_iff_continuousOn h).mpr (continuousOn_of_classification h)

theorem phase_diagram_iff_remaining (N : ℕ+) :
    (0 < criticalBeta N ∧
      ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
        ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
          ClassifiesPhases β phase) ↔
    (∀ β : ℝ, 1/1000 < β →
      ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
        ClassifiesPhases β phase) ∧
    (∀ γ δ : ℝ, 1/1000 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ) := by
  rw [phase_diagram_iff_above]
  constructor
  · rintro ⟨_,_,hu,hc⟩
    exact ⟨hc,hu⟩
  · rintro ⟨hc,hu⟩
    obtain ⟨b,hb,hm⟩ := exists_ordered N
    exact ⟨⟨b,high_temperature_lt_of_ordered hb hm,hm⟩,
      fun t ht => (continuousAt_of_classification (lt_trans (by norm_num : (0:ℝ) < 1/1000) ht)
        (hc t ht)).continuousWithinAt,hu,hc⟩

/-- With the original quantifiers, the remaining classification clauses can
also be checked solely on individual ergodic Gibbs laws. -/
theorem phase_diagram_iff_ergodic (N : ℕ+) :
    (0 < criticalBeta N ∧
      ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
        ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
          ClassifiesPhases β phase) ↔
    (∀ β : ℝ, 1/1000 < β →
      (∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
        ‖magnetization ν‖ = spontaneousMagnetization N β) ∧
      (∀ ν μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
        IsErgodicGibbsState β μ → magnetization ν = magnetization μ → ν = μ) ∧
      (∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
        IsPureGibbsState β ν)) ∧
    (∀ γ δ : ℝ, 1/1000 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ) := by
  rw [phase_diagram_iff_remaining]
  exact and_congr_left' (forall_congr' fun b => forall_congr' fun _ => classification_iff N b)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
