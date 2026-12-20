module

public import ONModel3D.StatisticalMechanics.LayerBridge.Gate
public import ONModel3D.StatisticalMechanics.Specification
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Conditional Jensen with the wall removed, ising-ii/lateral.md,
lines 57–66. The comparison is made at each exterior configuration
before averaging with the Gibbs law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory

variable {N : ℕ+} {Λ Ω J : Finset Site} {β : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_update_le_gate (β : ℝ) (hΛ : Λ ⊆ Ω) (hJ : neighborhood Λ ⊆ Ω ∪ J)
    (F : C(SpinConfiguration N,ℝ)) (hf : ∀ σ, 0 ≤ F σ) (σ : SpinConfiguration N) :
    (∫ τ, F τ ∂(updateLaw β Λ σ).toMeasure) ≤ Real.exp (12 * |β| * J.card) *
      ∫ η, F (fillRegion Λ σ η) * gateDensity β Λ Ω σ η ∂reference N Λ := by
  have hc : Continuous (fun η => F (fillRegion Λ σ η) * gateDensity β Λ Ω σ η) :=
    (F.continuous.comp (continuous_fill Λ σ)).mul
      ((continuous_weight β Λ (fun x => if x ∈ Ω then (σ x).val else 0)).div_const _)
  have he : (∫ τ, F τ ∂(updateLaw β Λ σ).toMeasure) =
      ∫ η, F (fillRegion Λ σ η) * conditionalDensity β Λ σ η ∂reference N Λ := by
    simp only [integral_updateLaw, resample, finiteExpectation, conditionalDensity,
      ← mul_div_assoc, integral_div]
  rw [he, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun η => mul_nonneg (hf _) (conditionalDensity_pos β Λ σ η).le)
    ((hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) ?_
  refine ae_of_all _ fun η => ?_
  exact (mul_le_mul_of_nonneg_left (conditional_le_gate β hΛ hJ σ η) (hf _)).trans_eq
    (mul_left_comm _ _ _)

theorem integral_log_le_gate (hg : IsGibbsState β μ) (hΛ : Λ ⊆ Ω)
    (hJ : neighborhood Λ ⊆ Ω ∪ J) (F H : C(SpinConfiguration N,ℝ)) (hf : ∀ σ, 0 < F σ)
    (hh : ∀ σ, (∫ η, F (fillRegion Λ σ η) * gateDensity β Λ Ω σ η ∂reference N Λ) ≤
      Real.exp (H σ)) :
    (∫ σ, Real.log (F σ) ∂μ.toMeasure) ≤ 12 * |β| * J.card + ∫ σ, H σ ∂μ.toMeasure := by
  have hlog : Continuous (fun σ => Real.log (F σ)) :=
    F.continuous.log fun σ => (hf σ).ne'
  have hi := hlog.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
  have hH := H.continuous.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
  let c := 12 * |β| * J.card
  rw [integral_update_of_gibbs hg Λ hi]
  refine (integral_mono (g := fun σ => c + H σ) (integrable_update_of_gibbs hg Λ hi)
    ((integrable_const c).add hH) ?_).trans_eq ?_
  · intro σ
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (μ := (updateLaw β Λ σ).toMeasure) (f := fun τ => Real.log (F τ))
      (Eventually.of_forall fun _ => Set.mem_univ _)
      (hlog.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hlog.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    simp only [Real.exp_log (hf _)] at hj
    apply Real.exp_le_exp.mp
    rw [Real.exp_add]
    exact (hj.trans (integral_update_le_gate β hΛ hJ F (fun τ => (hf τ).le) σ)).trans
      (mul_le_mul_of_nonneg_left (hh σ) (Real.exp_pos _).le)
  · rw [integral_add (integrable_const c) hH, integral_const, probReal_univ, one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
