module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Cross
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Marginal
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Shift
import Mathlib.Tactic.Abel

/-! Compare the returning bridge kernel on two successive sampled rows
with its value on independent rows, os/vector/surface.md, lines 12–40. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory Prism LayerChain Separation

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β) (r : ℕ)

theorem kernel_log_le {ν : ProbabilityMeasure (SpinConfiguration N)} {E : ℝ}
    (h : PairUpper D.k D.B 0 (1+r) D.μ ν E) :
    (∫ σ, Real.log (middleDensity D hβ r (rowAt D.k D.B 0 σ) (rowAt D.k D.B (1+r) σ))
      ∂D.μ.toMeasure) -
      (∫ x, ∫ y, Real.log (middleDensity D hβ r x y) ∂(rowLaw D.B D.μ).toMeasure
        ∂(rowLaw D.B D.μ).toMeasure) ≤ E + reverseEntropy D.B hβ D.μ r := by
  have hc : Continuous (fun z : D.Row × D.Row => middleDensity D hβ r z.1 z.2) := by
    simp_rw [middle_eq_bridge]
    exact (bridge (spin N D.B hβ) r).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst))
  obtain ⟨R, hR, hp, hi, he⟩ := pair_log_le h hc
    (fun z => middleDensity_pos D hβ r z.1 z.2) (integral_middleDensity D hβ r)
  have hrow := integral_row D.stationary D.k D.B (1+r)
    ⟨fun y => Real.log (R y), hR.log fun y => (hp y).ne'⟩
  rw [independent_middle, sub_le_iff_le_add]
  refine (he.trans (add_le_add_left (hrow.trans_le (marginal_optimal D hR hp hi)) E)).trans_eq ?_
  abel

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
