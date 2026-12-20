module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Box
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Uniform approximation of a continuous single-site reading passes
to the two box means in continuity/quenched.md (4), with constants
independent of the two scales and of the probability law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {N : ℕ+} {Q W : Spin N → ℝ} {ε : ℝ}

theorem abs_boxMean_sub_le (a : ℕ) (hε : ∀ v, |Q v - W v| ≤ ε) (σ : SpinConfiguration N) :
    |boxMean a Q σ - boxMean a W σ| ≤ ε := by
  have h := boxMean_mem_Icc a (W := fun v => Q v - W v) (b := -ε) (B := ε)
    (fun v => abs_le.mp (hε v)) σ
  rw [boxMean, Finset.sum_sub_distrib, mul_sub] at h
  exact abs_le.mpr h

theorem integral_sq_boxMean_le (ν : ProbabilityMeasure (SpinConfiguration N)) (a r : ℕ)
    (hQ : Continuous Q) (hW : Continuous W) (hε : ∀ v, |Q v - W v| ≤ ε) :
    (∫ σ, (boxMean a W σ - boxMean r W σ)^2 ∂ν.toMeasure) ≤
      2 * (∫ σ, (boxMean a Q σ - boxMean r Q σ)^2 ∂ν.toMeasure) + 8 * ε^2 := by
  have hi {F : Spin N → ℝ} (hF : Continuous F) :
      Integrable (fun σ => (boxMean a F σ - boxMean r F σ)^2) ν.toMeasure :=
    (((continuous_boxMean a hF).sub (continuous_boxMean r hF)).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc
    _ ≤ ∫ σ, 2 * (boxMean a Q σ - boxMean r Q σ)^2 + 8 * ε^2 ∂ν.toMeasure := by
      refine integral_mono (hi hW) (((hi hQ).const_mul 2).add (integrable_const _)) ?_
      intro σ
      have h := (abs_sub _ _).trans (add_le_add (abs_boxMean_sub_le a hε σ)
        (abs_boxMean_sub_le r hε σ))
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hs
      dsimp only [Pi.add_apply]
      linarith only [hs, sq_nonneg (2 * (boxMean a Q σ - boxMean r Q σ) -
        (boxMean a W σ - boxMean r W σ))]
    _ = _ := by
      rw [integral_add ((hi hQ).const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]

theorem integral_abs_boxMean_le (ν : ProbabilityMeasure (SpinConfiguration N)) (a r : ℕ)
    (hW : Continuous W) :
    (∫ σ, |boxMean a W σ - boxMean r W σ| ∂ν.toMeasure) ≤
      Real.sqrt (∫ σ, (boxMean a W σ - boxMean r W σ)^2 ∂ν.toMeasure) := by
  have hd : Continuous (fun σ => |boxMean a W σ - boxMean r W σ|) :=
    ((continuous_boxMean a hW).sub (continuous_boxMean r hW)).abs
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => x^2) := even_two.convexOn_pow
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using hc.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
    (μ := ν.toMeasure) (ae_of_all _ fun _ => Set.mem_univ _)
    (hd.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hd.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
