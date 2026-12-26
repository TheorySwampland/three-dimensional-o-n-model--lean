module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Optimizing the free angular parameter after the conditional average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram
open LeeYang (mean)
open FixedCenter.Large.Plane
open FixedCenter.Large.Lift (ramp)
open LayerBridge.Capacity (mean_add mean_const_mul)

/-- Put the fifth root of the unconditional magnetization in the planar estimate.
If the magnetization vanishes, both upper moments vanish as well. -/
theorem choose_scale (m : ℝ) (hm : 0 ≤ m) :
    ∃ t : ℝ, 0 < t ∧
      t * (2 ^ 3 * m ^ 3) + (t ^ 4)⁻¹ * (2 ^ 4 * m ^ 4) ≤ 24 * m ^ (16 / 5 : ℝ) := by
  rcases hm.eq_or_lt with h | h
  · subst m
    exact ⟨1, one_pos, by norm_num [Real.zero_rpow]⟩
  refine ⟨m ^ (1 / 5 : ℝ), Real.rpow_pos_of_pos h _, ?_⟩
  have h1 : m ^ (1 / 5 : ℝ) * m ^ 3 = m ^ (16 / 5 : ℝ) := by
    rw [← Real.rpow_natCast m 3, ← Real.rpow_add h]
    norm_num
  have h2 : ((m ^ (1 / 5 : ℝ)) ^ 4)⁻¹ * m ^ 4 = m ^ (16 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_neg h.le, ← Real.rpow_natCast m 4,
      ← Real.rpow_add h]
    norm_num
  exact le_of_eq (by linear_combination 8 * h1 + 16 * h2)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)

theorem continuous_price (t : V → ℝ) :
    Continuous fun σ => (conditional A hf σ).price t :=
  continuous_finsetSum _ fun x _ => (continuous_const.mul (continuous_moment A hf x 3)).add
    (continuous_const.mul (continuous_moment A hf x 4))

theorem mean_price {p : ℝ} (hp : p ≤ ∫ s, ramp (radius A.i A.j s) ∂sphereLaw N) :
    ∃ t : V → ℝ, (∀ x, 0 < t x) ∧
      p / Real.exp (2 * |6 * D| + 4) *
          mean (A.action f) (fun σ => (conditional A hf σ).price t) ≤
        24 * ∑ x, (A.m f x) ^ (16 / 5 : ℝ) := by
  choose t ht ht' using fun x => choose_scale (A.m f x)
    (Probe.m_nonneg A (fun y => (hf y).1) x)
  refine ⟨t, ht, ?_⟩
  have hH := Probe.continuous_action A f
  have hc (x : V) (k : ℕ) (r : ℝ) :
      Continuous fun σ => r * (conditional A hf σ).moment x k :=
    continuous_const.mul (continuous_moment A hf x k)
  unfold Rotor.price
  rw [mean_sum hH (fun x => (hc x 3 (t x)).fun_add (hc x 4 ((t x)^4)⁻¹)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mean_add _ (hc x 3 _) (hc x 4 _) hH, mean_const_mul, mean_const_mul, mul_add,
    mul_left_comm _ (t x), mul_left_comm _ ((t x)^4)⁻¹]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (mean_moment_le A hf hp x 3) (ht x).le)
    (mul_le_mul_of_nonneg_left (mean_moment_le A hf hp x 4)
      (inv_nonneg.mpr (pow_nonneg (ht x).le _)))).trans (ht' x)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
