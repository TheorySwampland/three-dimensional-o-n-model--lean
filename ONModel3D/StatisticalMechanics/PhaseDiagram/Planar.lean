module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PhaseReduction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Aligned

/-! In two components the positive magnetization set cannot have a gap.
Determining its value at the infimum is a separate continuity question. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

theorem monotoneOn_spontaneousMagnetization_two :
    MonotoneOn (spontaneousMagnetization 2) (Set.Ici 0) :=
  fun _ ha _ _ hab => XY.maximal_length_mono ha hab

theorem ordered_two_of_gt {β : ℝ} (hβ : criticalBeta 2 < β) :
    0 < spontaneousMagnetization 2 β := by
  have hb := (criticalBeta_pos 2).trans hβ
  rw [criticalBeta_eq_sInf] at hβ
  obtain ⟨γ,⟨hγ,hg⟩,hlt⟩ := exists_lt_of_csInf_lt
    (show {γ : ℝ | 0 < γ ∧ 0 < spontaneousMagnetization 2 γ}.Nonempty from exists_ordered 2) hβ
  exact hg.trans_le (monotoneOn_spontaneousMagnetization_two hγ.le hb.le hlt.le)

theorem ordered_two_iff_of_ne {β : ℝ} (hβ : 0 < β) (hn : β ≠ criticalBeta 2) :
    0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β :=
  ⟨fun hm => (criticalBeta_le_of_pos hβ hm).lt_of_ne hn.symm,ordered_two_of_gt⟩

theorem ordered_two_iff_of_critical_length
    (hl : ∀ ν : ProbabilityMeasure (SpinConfiguration 2),
      IsErgodicGibbsState (criticalBeta 2) ν →
        ‖magnetization ν‖ = spontaneousMagnetization 2 (criticalBeta 2))
    {β : ℝ} (hβ : 0 < β) :
    0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β :=
  ordered_interval (exists_ordered 2) (zero_at_critical_of_length hl)
    (fun _ _ ha hab hm => hm.trans_le
      (monotoneOn_spontaneousMagnetization_two ha.le (ha.trans hab).le hab.le)) hβ

theorem phase_diagram_two_iff_classification :
    (0 < criticalBeta 2 ∧
      ContinuousOn (spontaneousMagnetization 2) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 2 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
        ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
          ClassifiesPhases β phase) ↔
    ∀ β : ℝ, 1/1000 < β →
      ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
        ClassifiesPhases β phase := by
  rw [phase_diagram_iff_remaining]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro γ δ hγ hδ hm
  have hp : 0 < γ := lt_trans (by norm_num : (0:ℝ) < 1/1000) hγ
  exact hm.trans_le (monotoneOn_spontaneousMagnetization_two hp.le (hp.trans hδ).le hδ.le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
