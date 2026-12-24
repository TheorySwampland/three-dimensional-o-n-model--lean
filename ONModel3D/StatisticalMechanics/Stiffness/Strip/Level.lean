module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Ergodic
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Row
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Weight
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Phase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The averages of the heights and of the weights over a box obey the law of large
numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Compact (lift)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

/-- The averages of the weights converge to their mean. -/
theorem tendsto_cost (hβ : 0 < β) (hν : IsPhase β ν) (hm : Span.HasMoments β E ν n) :
    ∃ D : ℝ, 1 ≤ D ∧ Integrable (Span.cost β E n 0) ν.toMeasure ∧
      Tendsto (fun r : ℕ => ∫ σ, |boxAverage r (Span.cost β E n 0) σ - D| ∂ν.toMeasure) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hm 1 one_pos (by norm_num)
  have h1 : Integrable (Span.cost β E n 0) (shade E ν).toMeasure := by
    simpa only [Real.rpow_one] using (hC 0).1
  have hi : Integrable (Span.cost β E n 0) ν.toMeasure := by
    have h2 := (integrable_map_measure h1.aestronglyMeasurable
      (continuous_cover E).measurable.aemeasurable).mp h1
    exact h2.congr (.of_forall fun σ => Span.cost_cover β E n 0 σ)
  refine ⟨∫ σ, Span.cost β E n 0 σ ∂ν.toMeasure, ?_, hi, ?_⟩
  · have h3 := integral_mono (integrable_const (1:ℝ)) hi fun σ => Span.one_le_cost hβ.le E n 0 σ
    simpa using h3
  · obtain ⟨-, h4, h5⟩ := Amplitude.ergodic_of_phase hβ hν
    exact tendsto_boxAverage hν.stationary h5 hi

/-- The averages of the heights converge to their mean. -/
theorem tendsto_level (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    Tendsto (fun r : ℕ => ∫ σ, |boxAverage r (lift β E 0) σ - ⟪E.p, magnetization ν⟫_ℝ| ∂ν.toMeasure)
      atTop (𝓝 0) := by
  obtain ⟨e, he, hs, hu⟩ := Compact.exists_direction hβ hν ha
  have hi : Integrable (lift β E 0) ν.toMeasure :=
    Integrable.of_bound (measurable_height' hβ.le E.p 0).aestronglyMeasurable 1
      (.of_forall fun σ => by
        have h := height_mem hβ.le E σ 0
        change |height β 0 (amplitude E.p σ) 0| ≤ 1
        rw [abs_of_nonneg h.1]
        exact h.2)
  have h := tendsto_boxAverage hν.stationary (Amplitude.ergodic_of_phase hβ hν).2.2 hi
  rwa [Compact.integral_lift hs hβ hu.le 0] at h

theorem boxAverage_eq {f : Site → SpinConfiguration N → ℝ}
    (hf : ∀ x σ, f 0 (shift x σ) = f x σ) (r : ℕ) (σ : SpinConfiguration N) :
    ∑ x ∈ box r, f x σ = boxAverage r (f 0) σ * (box r).card := by
  rw [boxAverage, div_mul_cancel₀ _ (box_card_pos r).ne']
  exact Finset.sum_congr rfl fun x _ => (hf x σ).symm

/-- The number of sites of the source at the scale R. -/
theorem card_ratio (hL : 1 ≤ L) {R : ℕ} (hR : 1 ≤ R) :
    8 ≤ ((box (L * R)).card : ℝ) / (R:ℝ) ^ 3 ∧
      ((box (L * R)).card : ℝ) / (R:ℝ) ^ 3 ≤ (2 * L + 1) ^ 3 := by
  have hR0 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hL0 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hc : ((box (L * R)).card : ℝ) = (2 * (L * R) + 1) ^ 3 := by
    rw [Pressure.box_card]
    push_cast
    rfl
  rw [hc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), ← mul_pow]
  constructor
  · rw [show (8:ℝ) = 2 ^ 3 by norm_num, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have := mul_le_mul_of_nonneg_right hL0 (by linarith : (0:ℝ) ≤ R)
    linarith
  · refine pow_le_pow_left₀ (by positivity) ?_ 3
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
