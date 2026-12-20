module

public import ONModel3D.StatisticalMechanics.LayerBridge.Criterion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram

/-! Consequences of the reverse-entropy hypothesis for the zero phase,
ising-ii/lateral.md, lines 32–81. No symmetry is assumed beyond the
two indicated coordinate shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}
open PhaseDiagram

theorem eq_of_reverseRate_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hr : ReverseRate k hβ.le (isotropicState N β)) (hm : IsGibbsState β μ)
    (ht : ∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) μ = μ) :
    μ = isotropicState N β := by
  have hi := isotropicState_spec N β
  exact eq_of_reverseRate hβ hi.1 hi.2.1 (zeroPhase_all N β hβ hz).2
    (fun _ h₁ h₂ => stationary_eq_isotropic_of_zero hβ hz h₁ h₂) hr hm (Tangent.of_axes ht)

theorem critical_eq_of_reverseRate (hN : 2 ≤ N.val)
    (hr : ReverseRate k (criticalBeta_pos N).le (isotropicState N (criticalBeta N)))
    (hm : IsGibbsState (criticalBeta N) μ)
    (ht : ∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) μ = μ) :
    μ = isotropicState N (criticalBeta N) :=
  eq_of_reverseRate_of_zero (criticalBeta_pos N) (zero_at_critical_of_two_le hN) hr hm ht

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
