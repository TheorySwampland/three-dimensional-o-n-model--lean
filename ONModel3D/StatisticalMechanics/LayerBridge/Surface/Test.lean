module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Boundary
public import ONModel3D.StatisticalMechanics.Lateral.Entropy
import Mathlib.Tactic.Ring

/-! Testing the entropy bound with a uniform approximation to the log
likelihood. The two errors come from the mean and the exponential
normalization in os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_exp_likelihood (β : ℝ) (B : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : IsGibbsState β ν) (hμ : IsGibbsState β μ) :
    (∫ σ, Real.exp (likelihood β B μ ν σ) ∂ν.toMeasure) = 1 := by
  have hl (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Continuous (fun η => Real.log (windowDensity N B (β,ρ) η)) :=
    (windowDensity N B (β,ρ)).continuous.log fun η => (windowDensity_pos β ρ η).ne'
  refine (integral_window (resamplesWindow_of_gibbs hν B)
    ((hl μ).sub (hl ν)).rexp.measurable).trans ?_
  refine Eq.trans ?_ (integral_windowDensity_one (resamplesWindow_of_gibbs hμ B))
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only [Pi.sub_apply]
  rw [Real.exp_sub, Real.exp_log (windowDensity_pos _ _ _),
    Real.exp_log (windowDensity_pos _ _ _), div_mul_cancel₀ _ (windowDensity_pos _ _ _).ne']

theorem entropy_le_of_approx (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (B : Finset Site) {F : SpinConfiguration N → ℝ} (hF : Continuous F) {C D : ℝ}
    (hc : ∀ σ, |likelihood β B μ ν σ - F σ| ≤ C)
    (hd : (∫ σ, F σ ∂μ.toMeasure) ≤ Real.log (∫ σ, Real.exp (F σ) ∂ν.toMeasure) + D) :
    Lateral.entropy β B μ ν ≤ 2*C + D := by
  have hl := continuous_likelihood β B μ ν
  have he : Real.log (∫ σ, Real.exp (F σ) ∂ν.toMeasure) ≤ C := by
    have hi : Integrable (fun σ => Real.exp (F σ)) ν.toMeasure :=
      hF.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
    apply (Real.log_le_iff_le_exp (integral_exp_pos hi)).mpr
    calc
      _ ≤ ∫ σ, Real.exp C * Real.exp (likelihood β B μ ν σ) ∂ν.toMeasure := by
        refine integral_mono hi
          ((hl.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) ?_
        intro σ
        dsimp only
        rw [← Real.exp_add, Real.exp_le_exp]
        exact sub_le_iff_le_add.mp (abs_sub_le_iff.mp (hc σ)).2
      _ = _ := by rw [integral_const_mul, integral_exp_likelihood β B μ hν hμ, mul_one]
  calc
    Lateral.entropy β B μ ν ≤ ∫ σ, C + F σ ∂μ.toMeasure :=
      integral_mono (hl.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((continuous_const.add hF).integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun σ => sub_le_iff_le_add.mp (abs_sub_le_iff.mp (hc σ)).1)
    _ = C + ∫ σ, F σ ∂μ.toMeasure := by
      rw [integral_add (integrable_const _) (hF.integrable_of_hasCompactSupport (.of_compactSpace _)),
        integral_const, probReal_univ, one_smul]
    _ ≤ C + (C + D) := add_le_add le_rfl (hd.trans (add_le_add he le_rfl))
    _ = 2*C + D := by ring

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
