module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Equality
public import ONModel3D.StatisticalMechanics.PhaseDiagram.EndpointLength
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram

/-! The one-component phase diagram from the positive/free energy
identity of scalar-phase/README.md. Together with the continuous-spin
classification this proves the classification and continuity clauses
in every dimension. The temperature interval for N ≥ 3 remains open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter
open scoped Topology

open MeasureTheory

variable {N : ℕ+} {β : ℝ}

theorem phase_diagram_one :
    0 < criticalBeta 1 ∧
      ContinuousOn (spontaneousMagnetization 1) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 1 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 1 β ↔ criticalBeta 1 < β) ∧
        ∃ phase : MagnetizationSphere 1 β → ProbabilityMeasure (SpinConfiguration 1),
          ClassifiesPhases β phase :=
  phase_diagram_one_iff_ordered_length.mpr fun _ hb _ he =>
    Scalar.ergodic_length ((criticalBeta_pos 1).trans hb) he

theorem ergodic_length_all (hb : 0 < β) {ν : ProbabilityMeasure (SpinConfiguration N)}
    (he : IsErgodicGibbsState β ν) :
    ‖magnetization ν‖ = spontaneousMagnetization N β := by
  rcases (show 1 ≤ N.val from N.property).eq_or_lt with h | h
  · obtain rfl : N = 1 := PNat.eq h.symm
    exact Scalar.ergodic_length hb he
  · exact ergodic_length_of_two_le h hb he

theorem classifies_all (N : ℕ+) (hb : 0 < β) :
    ClassifiesPhases β (maximalPhase (N := N) hb) :=
  (maximalPhase_classifies_iff N hb).mpr fun _ he => ergodic_length_all hb he

theorem continuousOn_all (N : ℕ+) :
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) :=
  continuousOn_of_classification (fun _ hb => ⟨_,classifies_all N hb⟩)

theorem zero_at_critical_all (N : ℕ+) :
    spontaneousMagnetization N (criticalBeta N) = 0 :=
  (critical_classification_iff_zero N).mp ⟨_,classifies_all N (criticalBeta_pos N)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
