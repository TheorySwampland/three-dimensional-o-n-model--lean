module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Rate

/-! Two-axis periodicity at a fixed zero-magnetization temperature,
os/vector/bridge.md, lines 7–15. The plane model has no projected
coordinates. For more components the projected comparison is explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram Separation

variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {β : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem eq_of_projectionRate (hij : i ≠ j) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (hr : ProjectionRate i j β k)
    (hg : IsGibbsState β μ) (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) μ = μ) :
    μ = isotropicState N β :=
  eq_of_windows hβ hm (hr.windows hij hN hβ) hg ht

theorem critical_eq_of_projectionRate (hij : i ≠ j) (hN : 2 ≤ N.val)
    (hr : ProjectionRate i j (criticalBeta N) k) (hg : IsGibbsState (criticalBeta N) μ)
    (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) μ = μ) :
    μ = isotropicState N (criticalBeta N) :=
  eq_of_projectionRate hij hN (criticalBeta_pos N) (zero_at_critical_of_two_le hN) hr hg ht

theorem reverseRate_two (k : Fin 3) (hβ : 0 < β) (hb : β ≤ criticalBeta 2) :
    ReverseRate k hβ.le (isotropicState 2 β) := by
  have hi := isotropicState_spec 2 β
  have hw := (projectionRate_two β k).windows (by decide) (by decide) hβ
  exact (hw.products hβ (zero_two_of_le hβ hb) hi.1 hi.2.1).reverseRate hβ.le hi.1 hi.2.1

theorem eq_of_two_axes {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hβ : 0 < β) (hb : β ≤ criticalBeta 2) (hg : IsGibbsState β ν)
    (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) ν = ν) :
    ν = isotropicState 2 β :=
  eq_of_reverseRate_of_zero hβ (zero_two_of_le hβ hb) (reverseRate_two k hβ hb) hg ht

theorem critical_eq_two {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hg : IsGibbsState (criticalBeta 2) ν)
    (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) ν = ν) :
    ν = isotropicState 2 (criticalBeta 2) :=
  eq_of_two_axes (criticalBeta_pos 2) le_rfl hg ht

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
