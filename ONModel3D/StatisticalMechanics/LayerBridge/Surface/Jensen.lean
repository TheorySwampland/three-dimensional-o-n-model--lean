module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Transfer
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Test
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Apply exponential Jensen to the test minus the joint loss under the
independent coupling in os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory

variable {N : ℕ+}

theorem jensen_transfer (μ ν : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hF : Continuous F)
    {G : SpinConfiguration N → SpinConfiguration N → ℝ} (hG : Continuous (Function.uncurry G))
    {C : ℝ} (h : (∫ σ, ∫ τ, Real.exp (F σ - G σ τ) ∂ν.toMeasure ∂μ.toMeasure) ≤
      Real.exp C * ∫ τ, Real.exp (F τ) ∂ν.toMeasure) :
    (∫ σ, F σ ∂μ.toMeasure) ≤ Real.log (∫ τ, Real.exp (F τ) ∂ν.toMeasure) +
      (C + ∫ σ, ∫ τ, G σ τ ∂ν.toMeasure ∂μ.toMeasure) := by
  let H (p : SpinConfiguration N × SpinConfiguration N) := F p.1 - G p.1 p.2
  have hc : Continuous H := (hF.comp continuous_fst).sub hG
  have hi := (hF.comp continuous_fst).integrable_of_hasCompactSupport
    (μ := μ.toMeasure.prod ν.toMeasure) (.of_compactSpace _)
  have hj := hG.integrable_of_hasCompactSupport
    (μ := μ.toMeasure.prod ν.toMeasure) (.of_compactSpace _)
  have he : (∫ p, H p ∂μ.toMeasure.prod ν.toMeasure) =
      (∫ σ, F σ ∂μ.toMeasure) - ∫ σ, ∫ τ, G σ τ ∂ν.toMeasure ∂μ.toMeasure := by
    refine (integral_sub hi hj).trans ?_
    rw [integral_prod _ hi, integral_prod _ hj]
    simp only [Function.comp_apply, Function.uncurry_def, integral_const, probReal_univ, one_smul]
  have hexp := hc.rexp.integrable_of_hasCompactSupport
    (μ := μ.toMeasure.prod ν.toMeasure) (.of_compactSpace _)
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := μ.toMeasure.prod ν.toMeasure) (f := H) (ae_of_all _ fun _ => Set.mem_univ _)
    (hi.sub hj) hexp
  rw [he, integral_prod _ hexp] at hJ
  rw [← add_assoc, ← sub_le_iff_le_add, add_comm]
  apply Real.exp_le_exp.mp
  rw [Real.exp_add, Real.exp_log (integral_exp_pos
    (hF.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)))]
  exact hJ.trans h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
