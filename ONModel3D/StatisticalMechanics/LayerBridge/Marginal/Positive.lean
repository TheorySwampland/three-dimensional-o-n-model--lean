module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Focus
public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Average

/-! Positivity against arbitrary continuous nonnegative tests of the
coordinates outside a common plane, os/vector/patch.md, lines 58–67
and continuity/last-axis.md, lines 22–34. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open Filter MeasureTheory LeeYang

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+}
    {a j : Fin N} {S : Finset I} {V W F : (I → Spin N) → ℝ}

theorem nonneg_of_peak (hV : Continuous V) (ho : Observed a j S V)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ τ : I → Spin N,
      0 ≤ ∫ σ, peak a j S t τ σ * V σ ∂prior I N) (τ : I → Spin N) : 0 ≤ V τ := by
  refine ge_of_tendsto (tendsto_peak hV ho τ) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact div_nonneg (h t ht τ) (integral_nonneg fun σ => (peak_pos a j S t τ σ).le)

theorem integral_nonneg_of_peak (haj : a ≠ j) (S : Finset I) (hW : Continuous W)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ τ : I → Spin N,
      0 ≤ ∫ σ, peak a j S t τ σ * W σ ∂prior I N)
    (hF : Continuous F) (hf : ∀ σ, 0 ≤ F σ) (ho : Observed a j S F) :
    0 ≤ ∫ σ, F σ * W σ ∂prior I N := by
  obtain ⟨V, hV, hv, he⟩ := exists_average haj S hW
  have hp (σ : I → Spin N) : 0 ≤ V σ := by
    refine nonneg_of_peak hV hv (fun t ht τ => ?_) σ
    rw [he _ (continuous_peak a j S ht τ) (observed_peak a j S t τ)]
    exact h t ht τ
  rw [← he F hF ho]
  exact integral_nonneg fun σ => mul_nonneg (hf σ) (hp σ)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
end
