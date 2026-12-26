module

public import ONModel3D.StatisticalMechanics.Susceptibility.Easy.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Common

/-! It suffices to treat the isotropic zero-magnetization state with at least three components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Axial

open Filter MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ}

def ProductBound (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ k : Fin 3,
    c * Real.log R ≤ (R : ℝ) * correlation ν (Pi.single k (R : ℤ)) * boxSum ν R

theorem stationary (hN : 2 ≤ N.val) (hβ : 0 < β)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (h : ProductBound (isotropicState N β)) :
    ProductBound ν := by
  unfold ProductBound boxSum
  rw [Common.correlation_eq, Threshold.equal_kernel hN hβ ht hg]
  exact h

theorem of_disordered (hN : 2 ≤ N.val) (hd : β ∈ divergenceSet N)
    (h : 3 ≤ N.val → spontaneousMagnetization N β = 0 →
      ProductBound (isotropicState N β)) :
    ProductBound (isotropicState N β) := by
  by_cases he : N.val = 2 ∨ spontaneousMagnetization N β ≠ 0
  · exact Easy.bound hN hd.1 hd he
  push Not at he
  exact h (by omega) he.2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Axial
end
