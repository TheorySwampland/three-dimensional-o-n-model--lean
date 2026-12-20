module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointQFT
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarMesh

/-! The planar critical model satisfies both conclusions, with the
same state and the same susceptibility unit on all meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.WightmanAxiom StatisticalMechanics.PhaseDiagram

theorem exists_nonzero_qft_limit_two :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration 2 → Field 2),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      (∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw 2) (S : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
          StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ S W) ∧
      ∃ (a : ℕ → Spacing) (μ : FieldLaw 2) (S : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
        IsSpinLimit ν F a μ S W ∧ HasNonzeroTwoPoint (N := 2) W := by
  have hb := criticalBeta_pos 2
  exact ⟨XY.criticalState.val,planar_reflected_input.qft
    ⟨2 / (12 * Real.exp 2 * criticalBeta 2),by positivity,fun r _ => planar_linear r⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
