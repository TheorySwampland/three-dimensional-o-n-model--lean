module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Planar
public import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicPhase

/-! For two spin components, classification above the threshold requires
only uniqueness in the invariant sector. Below and at the threshold one
must also rule out symmetry breaking without a first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

theorem classification_two_iff_of_gt {β : ℝ} (hb : criticalBeta 2 < β) :
    (∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
      ClassifiesPhases β phase) ↔ UniqueIsotropic 2 β :=
  XY.classification_iff_of_ordered ((criticalBeta_pos 2).trans hb).le (ordered_two_of_gt hb)

theorem phase_diagram_two_iff_isotropic :
    (0 < criticalBeta 2 ∧
      ContinuousOn (spontaneousMagnetization 2) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 2 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 2 β ↔ criticalBeta 2 < β) ∧
        ∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
          ClassifiesPhases β phase) ↔
    (∀ β : ℝ, 1/1000 < β → UniqueIsotropic 2 β) ∧
      (∀ β : ℝ, 1/1000 < β → β ≤ criticalBeta 2 → IsIsotropic (XY.plusState β)) := by
  rw [phase_diagram_two_iff_classification]
  have hb (β : ℝ) (hβ : 1/1000 < β) : 0 ≤ β := le_trans (by norm_num) hβ.le
  constructor
  · intro hc
    refine ⟨fun β hβ => uniqueIsotropic_of_classification (hc β hβ),?_⟩
    intro β hβ hle
    obtain ⟨hu,hs⟩ := (XY.classification_iff_average (hb β hβ)).mp (hc β hβ)
    apply hs
    rcases hle.eq_or_lt with rfl | hlt
    · exact hu.zero_at_critical
    · exact spontaneousMagnetization_zero_of_lt (lt_trans (by norm_num) hβ) hlt
  · rintro ⟨hu,hi⟩ β hβ
    rcases le_or_gt β (criticalBeta 2) with hle | hgt
    · exact (XY.classification_iff_average (hb β hβ)).mpr ⟨hu β hβ,fun _ => hi β hβ hle⟩
    · exact (classification_two_iff_of_gt hgt).mpr (hu β hβ)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
