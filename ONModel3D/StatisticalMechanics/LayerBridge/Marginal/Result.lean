module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Rate
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Result

/-! Uniqueness under two coordinate shifts throughout the zero phase.
The projected estimate is now unconditional. See os/vector/bridge.md,
lines 7–15 and os/vector/patch.md, lines 58–67. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram Strip

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem reverseRate (hN : 2 ≤ N.val) (k : Fin 3) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) : ReverseRate k hβ.le (isotropicState N β) := by
  let i : Fin N := ⟨0,N.pos⟩
  let j : Fin N := ⟨1,hN⟩
  have hij : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have hi := isotropicState_spec N β
  have hw := (projectionRate hij hβ.le k).windows hij hN hβ
  exact (hw.products hβ hm hi.1 hi.2.1).reverseRate hβ.le hi.1 hi.2.1

theorem eq_of_two_axes_of_zero (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (hg : IsGibbsState β μ)
    (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) μ = μ) :
    μ = isotropicState N β :=
  eq_of_reverseRate_of_zero hβ hm (reverseRate hN k hβ hm) hg ht

theorem eq_of_two_axes (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hb : β ≤ criticalBeta N) (hg : IsGibbsState β μ)
    (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) μ = μ) :
    μ = isotropicState N β :=
  eq_of_two_axes_of_zero hN hβ (zero_of_le_critical_of_two_le hN hβ hb) hg ht

theorem critical_eq_of_two_axes (hN : 2 ≤ N.val) (hg : IsGibbsState (criticalBeta N) μ)
    (ht : ∀ l : Fin 3, l ≠ k → translate (Pi.single l 1) μ = μ) :
    μ = isotropicState N (criticalBeta N) :=
  eq_of_two_axes hN (criticalBeta_pos N) le_rfl hg ht

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
end
