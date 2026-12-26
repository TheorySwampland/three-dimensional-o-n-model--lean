module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Axial.Disordered

/-! The axial product bound of response/annulus.md on the entire divergent set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility

open Filter MeasureTheory

/-- A logarithmic lower bound couples axial correlations to the
susceptibility of the box at the same radius. -/
theorem axial_product_lower_bound (N : ℕ+) (hN : 2 ≤ N.val) (β : ℝ) (hβ : 0 < β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hd : ¬ Summable (correlation ν)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ k : Fin 3,
      c * Real.log R ≤ (R : ℝ) * correlation ν (Pi.single k (R : ℤ)) * boxSum ν R := by
  exact Axial.of_average hN hβ (Average.bound N β) ht hg hd

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility
end
