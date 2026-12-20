module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CriticalState
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignedWindow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarDiagram

/-! Use the phase-diagram theorem at the planar critical point.
The pure law selected by the invariant sector is the same law as the
planar critical state. No competing nonstationary Gibbs law is assumed
to be invariant or unique. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

theorem planar_critical_input :
    IsCriticalSpinState XY.criticalState.val ∧ HasPositiveSpinMoments XY.criticalState.val ∧
    IsReflectionPositiveState XY.criticalState.val.toMeasure := by
  have hc := (phase_diagram_two.2.2 (criticalBeta 2) phase_diagram_two.1).2.2
  obtain ⟨hν,hp,hr⟩ := criticalState_of_classification hc
  rw [← XY.critical_stationary_unique hν.stationary hν.gibbs]
  exact ⟨hν,hp,hr⟩

theorem planar_lowFrequency : LowFrequencyBound XY.criticalState.val (fejerConstant*36) (1/3) :=
  lowFrequency_of_reflection planar_critical_input.2.2 planar_critical_input.1.symmetric
    planar_critical_input.2.1.twoPoint_nonneg

/-- The state and the field unit are fixed before prescribing any mesh.
Nondegeneracy applies to any limit with convergence of mixed moments. -/
theorem planar_field :
    ∃ (z : Spacing → Spacing) (F : Spacing → SpinConfiguration 2 → Field 2),
      IsLatticeField z F ∧
      (∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw 2), StrictMono k ∧ Vanishing (a ∘ k) ∧
          Tendsto (fun j => XY.criticalState.val.map (F ((a ∘ k) j))) atTop (𝓝 μ)) ∧
      ∀ (a : ℕ → Spacing) (μ : FieldLaw 2), Vanishing a →
        HasFieldLimit atTop (fun j => XY.criticalState.val.map (F (a j))) μ →
        IsNondegenerate μ := by
  obtain ⟨hν,hp,hr⟩ := planar_critical_input
  let z := varianceUnit XY.criticalState.val hp.twoPoint_nonneg
  have hF := isLatticeField (N := 2) z
  refine ⟨z,latticeField z,hF,?_,fun _ _ ha hl => hν.nondegenerate_of_reflection hr hF ha hl⟩
  intro a ha
  obtain ⟨k,μ,hk,hμ⟩ := exists_weak_subseq_of_nonneg hν.stationary hF a
  exact ⟨k,μ,hk,ha.subseq hk,hμ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
