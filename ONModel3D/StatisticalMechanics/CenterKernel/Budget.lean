module

public import ONModel3D.StatisticalMechanics.CenterKernel.Comparison
public import ONModel3D.StatisticalMechanics.CenterKernel.Step
public import ONModel3D.StatisticalMechanics.CenterKernel.Sum
public import ONModel3D.StatisticalMechanics.CenterKernel.Infimum
import Mathlib.Tactic.Ring

/-! Sum the Gaussian tests along any strip. Each neighboring pair is
fully inside the strip and each site is charged at most twice,
center-kernel/latent.md, lines 48–63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {δ : ℝ} {a b j j₀ : ℕ}

namespace Comparison

variable (c : Comparison N)

theorem step_estimate (hβ : 0 ≤ c.β) (hj : 1 ≤ j) (hl : j+2 ≤ c.L)
    (ha : a ≤ j) (hb : j < b)
    {π : ProbabilityMeasure (Pattern N (c.band a b) × Pattern N (c.band a b))}
    (hπ : Plan (c.band a b) c.left c.right π) {t : ℝ} (ht : 0 < t) :
    c.value j ^ 2 ≤
      2 * c.β * charge π c.ω (c.layer j) (c.layer (j+1)) / t +
      2 * Real.exp t * (c.value (j+1) - c.value j) := by
  have hsub : c.layer j ∪ c.layer (j+1) ⊆ c.band a b :=
    Finset.union_subset (c.layer_sub_band ha hb.le) (c.layer_sub_band (by omega) hb)
  exact (c.cut hj (by omega)).step (background_gibbs N) hβ (ω := c.ω) (τ := c.τ)
    hπ hsub (c.inner_mono (Nat.le_succ j)) (c.next_inside j)
      (c.valid hβ (Nat.le_succ_of_le hj) hl) ht

theorem budget (hβ : 0 < c.β) (hj : 1 ≤ j₀) (ha : j₀ ≤ a) (hab : a ≤ b) (hb : b+1 ≤ c.L)
    (hδ : 0 < δ) (h : δ ≤ c.gap j₀)
    {π : ProbabilityMeasure (Pattern N (c.band a b) × Pattern N (c.band a b))}
    (hπ : Plan (c.band a b) c.left c.right π) {t : ℝ} (ht : 0 < t) :
    4 * δ^4 * ((b-a:ℕ):ℝ) ≤
      4 * c.β * (∫ z, squared (c.band a b) z ∂π.toMeasure) / t + 4 * Real.exp t := by
  refine sum_estimate hab hβ ht c.value
    (fun j => charge π c.ω (c.layer j) (c.layer (j+1))) (c.value_nonneg a)
    (c.value_le hβ.le (by omega) hb) (sum_charge c.k c.L c.mode (hj.trans ha) hab π c.ω) ?_
  intro j hj'
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj'
  have he := c.value_lower hβ.le hj (ha.trans h₁) (by omega) hδ h
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  rw [show ((2:ℝ) * δ ^ 2)^2 = 4 * δ ^ 4 by ring] at hsq
  exact hsq.trans (c.step_estimate hβ.le (by omega) (by omega) h₁ h₂ hπ ht)

end Comparison

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
