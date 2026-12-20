module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OneJoint

/-! The field-law projection of the common one-component construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent

open MeasureTheory Filter

/-- Unconditional one-component extraction, with joint mixed moments,
centering and a fixed test witnessing a nonzero field on every selected
subsequence. This is only the Euclidean nonzero assertion. -/
theorem exists_nonzero_subseq :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 1)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration 1 → Field 1),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      ∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw 1), StrictMono k ∧ Vanishing (a ∘ k) ∧
          HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧
          (∀ f : SpinTest 1, (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
          (1 ≤ ∫ ω, (ω (componentTest 0 plateau))^2 ∂μ.toMeasure) ∧
          μ.toMeasure ≠ Measure.dirac 0 := by
  obtain ⟨ν,hp,F,hν,_,_,_,hF,hall,_⟩ := exists_joint_subseq
  refine ⟨ν,varianceUnit ν hp.twoPoint_nonneg,F,hν,hF,fun a ha => ?_⟩
  obtain ⟨k,μ,_,hk,hak,hl,_,_,_,hc,hv,hne⟩ := hall a ha
  exact ⟨k,μ,hk,hak,hl,hc,hv,hne⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent
end
