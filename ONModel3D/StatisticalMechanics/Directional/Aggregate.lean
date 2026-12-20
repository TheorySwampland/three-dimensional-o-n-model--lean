module

public import ONModel3D.StatisticalMechanics.Directional.Slice

/-! A uniform one-site bound survives integration over the remaining
spins, as in ising-ii/random.md, lines 68–73. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

variable {N : ℕ+}

theorem aggregate (U : Finset Site) (σ : SpinConfiguration N)
    {H : SpinConfiguration N → Spin N → ℝ} (hh : Continuous (Function.uncurry H))
    (E : Set (Spin N)) {α : ℝ}
    (h : ∀ τ, (∫ s in E, H τ s ∂sphereLaw N) ≤ α * (∫ s, H τ s ∂sphereLaw N)) :
    (∫ s in E, prior U σ (fun τ => H τ s) ∂sphereLaw N) ≤
      α * (∫ s, prior U σ (fun τ => H τ s) ∂sphereLaw N) := by
  have hfull := prior_slice' U σ hh Set.univ
  have hc := continuous_slice hh Set.univ
  simp only [Measure.restrict_univ] at hfull hc
  rw [prior_slice' U σ hh E, hfull, prior, prior, ← integral_const_mul]
  exact integral_mono
    (((continuous_slice hh E).comp (continuous_fill U σ)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((hc.comp (continuous_fill U σ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul α)
    (fun η => h (fillRegion U σ η))

end QFTModel.ONModel3D.StatisticalMechanics.Directional
