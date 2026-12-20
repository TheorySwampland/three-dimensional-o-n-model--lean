module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Log
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Row
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Cross entropy for a row marginal and the expected log density of
an independent middle row, os/vector/surface.md, lines 12–40. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory LayerChain Prism Separation

variable {N : ℕ+} (D : Stack N)

theorem marginal_optimal {R : D.Row → ℝ} (hR : Continuous R) (hr : ∀ y, 0 < R y)
    (hi : (∫ y, R y ∂reference N D.B) = 1) :
    (∫ y, Real.log (R y) ∂(rowLaw D.B D.μ).toMeasure) ≤
      ∫ y, Real.log (D.marginal y) ∂(rowLaw D.B D.μ).toMeasure := by
  have h₁ := integral_rowLaw_marginal D.B D.gibbs
    ⟨fun y => Real.log (R y), hR.log fun y => (hr y).ne'⟩
  have h₂ := integral_rowLaw_marginal D.B D.gibbs ⟨fun y => Real.log (D.marginal y),
    D.marginal.continuous.log fun y => (D.marginal_pos y).ne'⟩
  have h := cross_entropy_le (reference N D.B) D.marginal.continuous hR
    D.marginal_pos hr (integral_windowDensity_one (resamplesWindow_of_gibbs D.gibbs _)) hi
  exact h₁.trans_le (h.trans_eq h₂.symm)

theorem independent_middle (hβ : 0 ≤ D.β) (r : ℕ) :
    (∫ x, ∫ y, Real.log (middleDensity D hβ r x y) ∂(rowLaw D.B D.μ).toMeasure
      ∂(rowLaw D.B D.μ).toMeasure) =
      (∫ y, Real.log (D.marginal y) ∂(rowLaw D.B D.μ).toMeasure) -
        reverseEntropy D.B hβ D.μ r := by
  let ρ := (rowLaw D.B D.μ).toMeasure
  have hc : Continuous (fun p : D.Row × D.Row => Real.log (middleDensity D hβ r p.1 p.2)) := by
    simp_rw [middle_eq_bridge]
    exact ((bridge (spin N D.B hβ) r).continuous.log (fun p => (bridge_pos _ _ p).ne')).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst))
  have hi : Integrable (fun p : D.Row × D.Row => Real.log (middleDensity D hβ r p.1 p.2))
      (ρ.prod ρ) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : Integrable (fun y => Real.log (D.marginal y)) ρ :=
    (D.marginal.continuous.log (fun y => (D.marginal_pos y).ne')).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hn (x : D.Row) : Integrable (fun y => Real.log (middleDensity D hβ r x y)) ρ :=
    (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [reverseEntropy_rowLaw D hβ r]
  unfold ρ at hi hm hn
  simp_rw [← middle_eq_bridge D hβ r, integral_sub hm (hn _)]
  rw [integral_sub (integrable_const _) hi.integral_prod_left]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
