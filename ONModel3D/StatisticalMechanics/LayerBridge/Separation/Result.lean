module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Rate
public import ONModel3D.StatisticalMechanics.LayerBridge.Result

/-! Application of the separated layer density criterion to the zero phase,
os/vector/bridge.md, lines 97–118. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem eq_of_products_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hp : Products β k (isotropicState N β)) (hm : IsGibbsState β μ)
    (ht : ∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) μ = μ) :
    μ = isotropicState N β := by
  have hi := isotropicState_spec N β
  exact eq_of_reverseRate_of_zero hβ hz (hp.reverseRate hβ.le hi.1 hi.2.1) hm ht

theorem critical_eq_of_products (hN : 2 ≤ N.val)
    (hp : Products (criticalBeta N) k (isotropicState N (criticalBeta N)))
    (hm : IsGibbsState (criticalBeta N) μ)
    (ht : ∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) μ = μ) :
    μ = isotropicState N (criticalBeta N) :=
  eq_of_products_of_zero (criticalBeta_pos N) (zero_at_critical_of_two_le hN) hp hm ht

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
