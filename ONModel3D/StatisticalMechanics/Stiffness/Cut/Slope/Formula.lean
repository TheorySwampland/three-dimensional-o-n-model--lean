module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Limit
import Mathlib.Tactic.Ring

/-! The slope of a mean over the signs in infinite volume is the slope at the
cover of the environment. It is measurable in the environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open MeasureTheory Slope
open Local (pairLaw)
open Mark (Axes)
open Color (cover quench continuous_cover)
open scoped Classical

variable {N : ℕ+} {β : ℝ} {E : Axes N}
  {B : Finset Site} {H : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ}

theorem score_eq (β : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    score β E x η = Local.score β 0 E none x η := by
  funext ω
  simp only [score, Local.score, Local.tension, Local.free_none, true_or, ite_true, zero_add,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The slope at an environment is the slope in infinite volume at its cover. -/
theorem slope_eq (β : ℝ) (E : Axes N) (H : SpinConfiguration N → ℝ)
    (D : Site → SpinConfiguration N → ℝ) (x : Site) (η : SpinConfiguration N) :
    slope β E H D x η = boxSlope β E H D none x (cover E η) := by
  have h1 : pairLaw β 0 E none (cover E η) = signLaw β E η := signLaw_cover η
  have h2 : Local.score β 0 E none x (cover E η) = score β E x η := by
    rw [← score_eq]
    funext ω
    simp only [score, (amplitude_cover E η).1, (amplitude_cover E η).2]
  rw [boxSlope, boxCov, h1, h2]
  rfl

theorem quench_eq_boxMean (cH : Continuous H) (η : SpinConfiguration N) :
    quench β 0 E H η = boxMean β E H none (cover E η) := by
  have h1 : pairLaw β 0 E none (cover E η) = signLaw β E η := signLaw_cover η
  rw [quench_eq cH, boxMean, h1]
  rfl

theorem measurable_slope (hβ : 0 ≤ β) (cH : Continuous H) (hH : DependsOn H (B : Set Site))
    {x : Site} (cD : Continuous (D x)) (hD : DependsOn (D x) (B : Set Site)) :
    Measurable (slope β E H D x) := by
  simp only [funext (slope_eq β E H D x)]
  exact (measurable_boxSlope hβ cH hH cD hD none).comp (continuous_cover E).measurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
