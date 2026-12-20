module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DominatedPhase
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PeriodicMesh

/-! At zero spontaneous magnetization the projection comparison and the
two-coordinate recovery determine each bounded Gibbs summand. The
summand itself need not be invariant under translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped NNReal ENNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem stationary_eq_of_zero (hn : 3 ≤ N.val) (hb : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν) :
    μ = ν := by
  obtain ⟨i,j,h⟩ := distinct_axes (N := N) (by omega)
  exact Amplitude.eq_stationary_of_projection h hb hm ht' hg'
    (.of_stationary ht hg) (Activation.stationary_projected_eq hn h hb hm ht hg ht' hg')

theorem stationary_pure_of_zero (hn : 3 ≤ N.val) (hb : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) : IsPureGibbsState β μ := by
  obtain ⟨i,j,h⟩ := distinct_axes (N := N) (by omega)
  apply pure_of_dominated hg
  intro ν hν C hc
  have ha : ν.toMeasure ≪ μ.toMeasure := by
    apply Measure.absolutelyContinuous_of_le_smul (c := (C : ℝ≥0∞))
    rwa [Measure.coe_nnreal_smul]
  have hp := Activation.projected_eq hn h hb hm ht hg ht hg hν hg hc
    (show μ.toMeasure ≤ (1 : ℝ≥0) • μ.toMeasure by rw [one_smul])
  exact Amplitude.eq_stationary_of_projection h hb hm ht hg ⟨hν,μ,ht,hg,ha⟩ hp

theorem zeroPhase_of_three (hn : 3 ≤ N.val) : ZeroPhase N := by
  intro β hb hm
  obtain ⟨ht,hg,_⟩ := isotropicState_spec N β
  exact ⟨fun _ hμ _ hν => stationary_eq_of_zero hn hb hm hμ.1 hμ.2.1 hν.1 hν.2.1,
    stationary_pure_of_zero hn hb hm ht hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
