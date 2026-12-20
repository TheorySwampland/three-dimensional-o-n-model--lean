module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarEnergy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Symmetry

/-! Every clause of the two-component phase diagram holds outside one
countable set. Removing it is equivalent to equality of two specific
mean energies at every remaining temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

def planarException : Set ℝ :=
  {β | 0 < β ∧ meanBondSum (XY.freeState β) < meanBondSum (XY.plusState β)}

theorem planarException_countable : planarException.Countable := by
  obtain ⟨E,he,hi,_⟩ := phase_diagram_two_off_energy_gap
  exact he.mono fun β hβ => (hi β).mpr hβ

theorem phase_diagram_two_off_countable :
    0 < criticalBeta 2 ∧ planarException.Countable ∧
    ∀ β : ℝ, 0 < β → β ∉ planarException →
      ContinuousAt (spontaneousMagnetization 2) β ∧
      spontaneousMagnetization 2 β ∈ Set.Icc (0:ℝ) 1 ∧
      (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
      ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
        ClassifiesPhases β phase := by
  refine ⟨criticalBeta_pos 2,planarException_countable,?_⟩
  intro β hβ hn
  obtain ⟨E,_,hi,h⟩ := phase_diagram_two_off_energy_gap
  obtain ⟨hc,hm,ho,hu,_⟩ := h β hβ (fun he => hn ((hi β).mp he))
  exact ⟨hc,hm,ho,(XY.classification_iff_isotropic hβ.le).mpr hu⟩

theorem phase_diagram_two_iff_equal_energy :
    (0 < criticalBeta 2 ∧
      ContinuousOn (spontaneousMagnetization 2) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 2 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
        ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
          ClassifiesPhases β phase) ↔
    ∀ β : ℝ, 1/1000 < β → meanBondSum (XY.freeState β) = meanBondSum (XY.plusState β) := by
  rw [phase_diagram_two_iff_classification]
  exact forall_congr' fun _ => forall_congr' fun h =>
    XY.classification_iff_energy (lt_trans (by norm_num) h)

theorem phase_diagram_two_iff_free_average :
    (0 < criticalBeta 2 ∧
      ContinuousOn (spontaneousMagnetization 2) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 2 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
        ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
          ClassifiesPhases β phase) ↔
    ∀ β : ℝ, 0 < β → XY.freeState β = orthogonalAverage (XY.plusState β) := by
  constructor
  · intro h β hβ
    exact (XY.classification_iff_free_average hβ).mp (h.2.2 β hβ).2.2
  · intro h
    apply phase_diagram_two_iff_classification.mpr
    intro β hb
    have hβ : 0 < β := lt_trans (by norm_num) hb
    exact (XY.classification_iff_free_average hβ).mpr (h β hβ)

theorem phase_diagram_two_iff_empty :
    (0 < criticalBeta 2 ∧
      ContinuousOn (spontaneousMagnetization 2) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 2 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
        ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
          ClassifiesPhases β phase) ↔ planarException = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro β he
    exact he.2.ne ((XY.classification_iff_energy he.1).mp (h.2.2 β he.1).2.2)
  · intro he
    have h := phase_diagram_two_off_countable.2.2
    rw [he] at h
    exact ⟨criticalBeta_pos 2,fun b hb => (h b hb (Set.notMem_empty _)).1.continuousWithinAt,
      fun b hb => (h b hb (Set.notMem_empty _)).2⟩


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
