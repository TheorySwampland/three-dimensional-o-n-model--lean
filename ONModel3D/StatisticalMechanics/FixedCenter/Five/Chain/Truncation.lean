module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Young
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Truncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Below the truncation threshold, trade the slope against exact quadratic
cost. Larger displacements are paid for using the threshold probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open Heat

variable {ℓ k h C D δ u v : ℝ}

/-- A uniform coefficient for the two terms of the one-site estimate. -/
def coefficient (D C : ℝ) := 4 + 8 * C + 2 * D ^ 2

theorem coefficient_pos (D : ℝ) (hC : 0 ≤ C) : 0 < coefficient D C := by
  unfold coefficient
  positivity

theorem one_site (hl : 1 ≤ ℓ) (hl' : ℓ ≤ 2) (hk : 1 ≤ k) (hh : 0 < h)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : u + v ≤ D ^ 2) :
    δ * (u + v + 4 * C * δ) ≤ coefficient D C *
      (k * truncated h δ + k ^ (1 - ℓ) * (u ^ ℓ + v ^ ℓ) + truncated h δ / h ^ 2) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hc := (regular_truncated hh).nonneg δ
  have hs : 0 ≤ k * truncated h δ := mul_nonneg hk0.le hc
  have hu' : 0 ≤ k ^ (1 - ℓ) * (u ^ ℓ + v ^ ℓ) := by positivity
  have hp := (coefficient_pos D hC).le
  have he : 4 + 8 * C ≤ coefficient D C := by
    unfold coefficient
    exact le_add_of_nonneg_right (by positivity)
  have h1 : 1 ≤ coefficient D C := by linarith
  rcases le_total δ h with hsmall|hlarge
  · have ht := truncated_eq hh (show |δ| ≤ h by rwa [abs_of_nonneg hδ])
    have hb' : 2 * k * δ ^ 2 + 4 * C * δ ^ 2 ≤ coefficient D C * (k * truncated h δ) := by
      rw [ht]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
      nlinarith only [mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hk)) (sq_nonneg δ)]
    rw [mul_add, mul_add (coefficient _ _)]
    have hlv := le_mul_of_one_le_left hu' h1
    have hp' := mul_nonneg hp (div_nonneg hc (sq_nonneg h))
    linarith only [hb', hlv, hp', young hk0 hl hl' hu hδ hδ', young hk0 hl hl' hv hδ hδ']
  · have ht := truncated_ge hh (show h ≤ |δ| by rwa [abs_of_nonneg hδ])
    rw [abs_of_nonneg hδ] at ht
    have hhalf : 1 / 2 ≤ truncated h δ / h ^ 2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [ht, mul_le_mul_of_nonneg_left hlarge hh.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hhalf.trans (le_add_of_nonneg_left (add_nonneg hs hu'))) hp)
    have hub := mul_le_of_le_one_left (show 0 ≤ u + v + 4 * C * δ by positivity) hδ'
    unfold coefficient
    linarith only [hub, hb, mul_le_of_le_one_right hC hδ']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
