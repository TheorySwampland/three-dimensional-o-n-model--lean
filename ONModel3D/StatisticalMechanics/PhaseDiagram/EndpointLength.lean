module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PhaseReduction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.EndpointClassification

/-! The exact one-component phase statement has only one remaining input:
exclusion of shorter ergodic magnetizations above the critical point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

theorem phase_diagram_one_iff_ordered_length :
    (0 < criticalBeta 1 ∧
      ContinuousOn (spontaneousMagnetization 1) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 1 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 1 β ↔ criticalBeta 1 < β) ∧
        ∃ phase : MagnetizationSphere 1 β → ProbabilityMeasure (SpinConfiguration 1),
          ClassifiesPhases β phase) ↔
    ∀ β : ℝ, criticalBeta 1 < β → ∀ ν : ProbabilityMeasure (SpinConfiguration 1),
      IsErgodicGibbsState β ν → ‖magnetization ν‖ = spontaneousMagnetization 1 β := by
  rw [phase_diagram_one_iff]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  exact closed_ergodic_of_classification fun β hβ =>
    (classification_one_iff hβ.le).mpr (endpoint_length_of_ordered_input h β hβ)

theorem continuousAt_one_of_length {β : ℝ} (hβ : 0 < β)
    (h : criticalBeta 1 < β → ∀ ν : ProbabilityMeasure (SpinConfiguration 1),
      IsErgodicGibbsState β ν → ‖magnetization ν‖ = spontaneousMagnetization 1 β) :
    ContinuousAt (spontaneousMagnetization 1) β := by
  rcases le_or_gt β (criticalBeta 1) with he | he
  · exact continuousAt_of_classification hβ (classify_one_of_le hβ.le he)
  · exact continuousAt_of_maximal_length hβ (h he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
