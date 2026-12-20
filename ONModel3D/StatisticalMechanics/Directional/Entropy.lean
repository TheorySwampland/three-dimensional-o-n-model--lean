module

public import ONModel3D.StatisticalMechanics.Lateral.Entropy

/-! Testing the finite-window entropy by the log likelihood of its two
positive densities, ising-ii/random.md, lines 26–32 and 114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

variable {N : ℕ+} {μ ν : ProbabilityMeasure (SpinConfiguration N)} {S : Finset Site} {d β : ℝ}

theorem entropy_le (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν)
    (h : ∀ F : C(SpinConfiguration N, ℝ), DependsOn (⇑F) (S : Set Site) →
      (∫ σ, Real.exp (F σ) ∂ν.toMeasure) ≤ 1 → (∫ σ, F σ ∂μ.toMeasure) ≤ d) :
    Lateral.entropy β S μ ν ≤ d := by
  have hl (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Continuous (fun η => Real.log (windowDensity N S (β, ρ) η)) :=
    (windowDensity N S (β, ρ)).continuous.log fun η => (windowDensity_pos β ρ η).ne'
  let T : C(Pattern N S, ℝ) := ⟨_, (hl μ).sub (hl ν)⟩
  refine h (observe T) (fun σ τ he => congrArg T (funext fun i => he i.val i.property)) ?_
  refine ((integral_window (resamplesWindow_of_gibbs hg' S) T.continuous.rexp.measurable).trans
    (Eq.trans ?_ (integral_windowDensity_one (resamplesWindow_of_gibbs hg S)))).le
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  change Real.exp (Real.log (windowDensity N S (β, μ) η) -
    Real.log (windowDensity N S (β, ν) η)) * _ = _
  rw [Real.exp_sub, Real.exp_log (windowDensity_pos β μ η),
    Real.exp_log (windowDensity_pos β ν η), div_mul_cancel₀ _ (windowDensity_pos β ν η).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Directional
