module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The smoothed optimum is Lipschitz in the standard deviation, including at
zero, by comparing fixed dual potentials with a common Lipschitz constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport
open scoped NNReal

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π ρ : Measure ((ι → ℝ) × (ι → ℝ))}
    {φ ψ : (ι → ℝ) → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {H : ℝ≥0}

theorem observed_sub_le (hφ : LipschitzWith H φ) (hi : Integrable id μ) (s t : ℝ) :
    (∫ z, φ z ∂observed μ id s) - (∫ z, φ z ∂observed μ id t) ≤
      H * (∫ g, ‖g‖ ∂noise ι) * dist s t := by
  have hI (r : ℝ) := integrable_lipschitz_comp hφ (integrable_read hi r)
  rw [integral_observed_eq μ measurable_id s hφ.continuous.measurable,
    integral_observed_eq μ measurable_id t hφ.continuous.measurable, ← integral_sub (hI s) (hI t)]
  calc
    _ ≤ ∫ u, (H : ℝ) * ‖u.2‖ * dist s t ∂μ.prod (noise ι) := by
      refine integral_mono ((hI s).sub (hI t))
        ((((integrable_noise ι).norm.comp_snd μ).const_mul _).mul_const _) fun u => ?_
      have h := hφ.dist_le_mul (read id s u) (read id t u)
      rw [Real.dist_eq, read, read, dist_add_left, dist_eq_norm, ← sub_smul,
        norm_smul, ← dist_eq_norm, mul_comm (dist s t), ← mul_assoc] at h
      exact (abs_le.mp h).2
    _ = _ := by
      rw [integral_mul_const, integral_const_mul, integral_fun_snd, probReal_univ, one_smul]

theorem dualValue_sub_le (hφ : LipschitzWith H φ) (hψ : LipschitzWith H ψ)
    (hi : Integrable id μ) (hj : Integrable id ν) (s t : ℝ) :
    dualValue μ ν φ ψ s - dualValue μ ν φ ψ t ≤
      (2 * H * (∫ g, ‖g‖ ∂noise ι)) * dist s t := by
  unfold dualValue
  linarith only [observed_sub_le hφ hi s t, observed_sub_le hψ hj s t]

theorem heatCost_sub_le (hc : LipschitzWith H (cost (ι := ι) c))
    (hi : Integrable id μ) (hj : Integrable id ν)
    (hp : IsOptimal (observed μ id σ) (observed ν id σ) (cost c) ρ) (t : ℝ) :
    heatCost μ ν c σ - heatCost μ ν c t ≤
      (2 * H * (∫ g, ‖g‖ ∂noise ι)) * dist σ t := by
  have := probability_observed μ measurable_id σ
  obtain ⟨φ, ψ, h, hφ, hψ⟩ := exists_controlled_dual hc
    (integrable_observed measurable_id hi σ) (integrable_observed measurable_id hj σ) hp
  rw [heatCost_eq_dual hp h hi hj]
  exact (sub_le_sub_left (dualValue_le_heatCost ⟨_, hc⟩ h hi hj t) _).trans
    (dualValue_sub_le hφ hψ hi hj σ t)

theorem continuousOn_heatCost (hc : RegularCost c L)
    (hi : Integrable id μ) (hj : Integrable id ν) (hπ : IsOptimal μ ν (cost c) π)
    (he : ∀ s : ℝ, 0 < s →
      ∃ ρ, IsOptimal (observed μ id s) (observed ν id s) (cost c) ρ) :
    ContinuousOn (heatCost μ ν c) (Ici 0) := by
  obtain ⟨H, hH⟩ := hc.lipschitz_cost (ι := ι)
  let B : ℝ := 2 * H * (∫ g, ‖g‖ ∂noise ι)
  have aux (s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
      heatCost μ ν c s - heatCost μ ν c t ≤ B * dist s t := by
    rcases hs.eq_or_lt with rfl|h
    · exact heatCost_sub_le (σ := 0) (ρ := π) hH hi hj
        (by simpa only [observed_zero] using hπ) _
    · exact heatCost_sub_le hH hi hj (he s h).choose_spec _
  suffices LipschitzOnWith B.toNNReal (heatCost μ ν c) (Ici 0) from this.continuousOn
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht =>
    le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B) dist_nonneg)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨aux s hs t, by rw [dist_comm]; exact aux t ht s⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
