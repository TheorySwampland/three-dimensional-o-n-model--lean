module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarReduction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.MeanEnergy

/-! The two-component phase diagram away from possible jumps of the mean
bond energy. No regularity premise is imposed on the ordered interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {β : ℝ}

theorem classification_two_iff_energy (hβ : criticalBeta 2 < β) :
    (∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
      ClassifiesPhases β phase) ↔
      meanBondSum (XY.freeState β) = meanBondSum (XY.plusState β) :=
  (classification_two_iff_of_gt hβ).trans
    (XY.uniqueIsotropic_iff_energy ((criticalBeta_pos 2).trans hβ))

theorem countable_ordered_exceptions_two :
    {β : ℝ | criticalBeta 2 < β ∧
      ¬ ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
        ClassifiesPhases β phase}.Countable := by
  apply XY.countable_isotropic_exceptions.mono
  intro β h
  exact ⟨(criticalBeta_pos 2).trans h.1,fun hu =>
    h.2 ((classification_two_iff_of_gt h.1).mpr hu)⟩

theorem countable_discontinuities_two :
    {β : ℝ | 0 < β ∧ ¬ ContinuousAt (spontaneousMagnetization 2) β}.Countable := by
  apply XY.countable_isotropic_exceptions.mono
  intro β h
  exact ⟨h.1,fun hu => h.2 (hu.continuousAt_magnetization h.1)⟩

/-- The exceptional set can be taken to be exactly the temperatures of a
strict difference between the free and aligned energy densities. -/
theorem phase_diagram_two_off_energy_gap :
    ∃ E : Set ℝ, E.Countable ∧
      (∀ β : ℝ, β ∈ E ↔ 0 < β ∧ meanBondSum (XY.freeState β) < meanBondSum (XY.plusState β)) ∧
      ∀ β : ℝ, 0 < β → β ∉ E →
        ContinuousAt (spontaneousMagnetization 2) β ∧
        spontaneousMagnetization 2 β ∈ Set.Icc (0:ℝ) 1 ∧
        (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
        UniqueIsotropic 2 β ∧
        (criticalBeta 2 < β →
          ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
            ClassifiesPhases β phase) := by
  refine ⟨{β : ℝ | 0 < β ∧ ¬ UniqueIsotropic 2 β},XY.countable_isotropic_exceptions,?_,?_⟩
  · intro β
    change (0 < β ∧ ¬ UniqueIsotropic 2 β) ↔ _
    refine and_congr_right fun hβ => ?_
    rw [XY.uniqueIsotropic_iff_energy hβ]
    have hn := XY.meanBondSum_le_plus hβ.le (XY.freeState_stationary hβ.le)
      (XY.freeState_gibbs β)
    exact ⟨fun h => lt_of_le_of_ne hn h,fun h => h.ne⟩
  · intro β hβ h
    have hu : UniqueIsotropic 2 β := Classical.byContradiction fun hn => h ⟨hβ,hn⟩
    refine ⟨hu.continuousAt_magnetization hβ,spontaneousMagnetization_mem_Icc 2 β,?_,hu,
      fun hgt => (classification_two_iff_of_gt hgt).mpr hu⟩
    by_cases he : β = criticalBeta 2
    · subst β
      simp [hu.zero_at_critical]
    exact ordered_two_iff_of_ne hβ he

theorem phase_diagram_two_iff_energy :
    (0 < criticalBeta 2 ∧
      ContinuousOn (spontaneousMagnetization 2) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 2 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
        ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
          ClassifiesPhases β phase) ↔
    (∀ β : ℝ, 1/1000 < β → meanBondSum (XY.freeState β) = meanBondSum (XY.plusState β)) ∧
      (∀ β : ℝ, 1/1000 < β → β ≤ criticalBeta 2 → IsIsotropic (XY.plusState β)) := by
  rw [phase_diagram_two_iff_isotropic]
  exact and_congr_left' (forall_congr' fun _ => forall_congr' fun h =>
    XY.uniqueIsotropic_iff_energy (lt_trans (by norm_num) h))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
