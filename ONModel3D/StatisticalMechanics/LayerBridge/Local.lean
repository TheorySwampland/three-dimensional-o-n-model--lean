module

public import ONModel3D.StatisticalMechanics.LayerBridge.Approximation
public import ONModel3D.StatisticalMechanics.LayerBridge.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local approximation of the endpoint score, ising-ii/lateral.md,
lines 46–55. The diagonal term has twice as many transfer steps and
enters the score with coefficient one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory LayerChain

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def tileCost (β : ℝ) (r : ℕ) : ℝ := 12 * |β| * (r+1:ℝ)

theorem tileCost_nonneg (β : ℝ) (r : ℕ) : 0 ≤ tileCost β r := by
  unfold tileCost
  positivity

theorem score_tile (k : Fin 3) (b m : ℕ) (hβ : 0 ≤ β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ) (σ : SpinConfiguration N) :
    |score (face k (radius b m)) hβ ν r σ -
      (∑ x ∈ centers k b m, score (move x (face k b)) hβ ν r σ)| ≤
      ((centers k b m).card : ℝ) * (tileCost β r * rim k b) := by
  have hi (B : Finset Site) : Integrable (logPower B hβ r σ) ν.toMeasure := by
    have hc : Continuous (logPower B hβ r σ) := by
      simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
        (continuous_logPower N B hβ r).comp ((continuous_const (y := σ)).prodMk continuous_id)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : |(∫ τ, logPower (face k (radius b m)) hβ r σ τ ∂ν.toMeasure) -
      (∑ x ∈ centers k b m, ∫ τ, logPower (move x (face k b)) hβ r σ τ ∂ν.toMeasure)| ≤
      ((centers k b m).card : ℝ) * ((r+1:ℝ) * (6 * |β| * rim k b)) := by
    rw [← integral_finsetSum _ (fun x _ => hi (move x (face k b))),
      ← integral_sub (hi _) (integrable_finsetSum _ fun x _ => hi (move x (face k b))),
      ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C :=
      ((centers k b m).card : ℝ) * ((r+1:ℝ) * (6 * |β| * rim k b)))
      (ae_of_all _ fun τ => by rw [Real.norm_eq_abs]; exact logPower_tile k b m hβ r σ τ)
      ).trans_eq (by simp)
  simp only [score_apply, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [sub_sub_sub_comm, ← sub_div]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  refine (add_le_add (div_le_div_of_nonneg_right
    (logPower_tile k b m hβ (2*r+1) σ σ) zero_le_two) he).trans_eq ?_
  unfold tileCost
  push_cast
  ring

theorem total_tile (k : Fin 3) (b m : ℕ) (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (r : ℕ) (hl : ∀ x : Site, x k = 0 → translate x μ = μ) :
    |total (face k (radius b m)) hβ ν r μ -
      ((centers k b m).card : ℝ) * total (face k b) hβ ν r μ| ≤
      ((centers k b m).card : ℝ) * (tileCost β r * rim k b) :=
  total_tile_le k b m hβ ht r hl (score_tile k b m hβ ν r)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
end
