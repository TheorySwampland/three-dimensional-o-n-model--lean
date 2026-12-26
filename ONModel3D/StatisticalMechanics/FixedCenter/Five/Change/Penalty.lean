module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Scale
import Mathlib.Tactic

/-! The entropy term includes one factor of the interpolation time. The
short backward step cancels this factor before summing over the replicas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open Coordinate (scale)

variable {D A K R t b ℓ m M Y entropy U L k W : ℝ} {n : ℕ}

theorem entropy_rate_le (hD : 0 ≤ D) (ht : 0 < t) (htn : t * n ≤ Y)
    (hℓ : t / 2 ≤ ℓ) (hℓ' : ℓ ≤ 1) (hS : entropy ≤ D * t ^ 2 * n + ℓ * Y) :
    entropy ≤ (2 * D + 1) * Y ∧ (1 + ℓ⁻¹) * entropy ≤ (4 * D + 2) * Y := by
  have hp : 0 < ℓ := (half_pos ht).trans_le hℓ
  have hY := (mul_nonneg ht.le (Nat.cast_nonneg _)).trans htn
  have h0 : entropy ≤ ℓ * ((2 * D + 1) * Y) := by
    calc
      _ ≤ D * t ^ 2 * n + ℓ * Y := hS
      _ = D * t * (t * n) + ℓ * Y := by ring
      _ ≤ D * (2 * ℓ) * Y + ℓ * Y :=
        add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hℓ]) hD)
          htn (by positivity) (by positivity)) _
      _ = _ := by ring
  have hs := h0.trans (mul_le_of_le_one_left (by positivity) hℓ')
  refine ⟨hs, ?_⟩
  have hi := mul_le_mul_of_nonneg_left h0 (inv_pos.mpr hp).le
  rw [inv_mul_cancel_left₀ hp.ne'] at hi
  rw [add_mul, one_mul]
  linarith only [hi, hs]

theorem entropy_le (hD : 0 ≤ D) (ht : 0 < t) (htn : t * n ≤ Y)
    (hℓ : t / 2 ≤ ℓ) (hℓ' : ℓ ≤ 1) (hS : entropy ≤ D * t ^ 2 * n + ℓ * Y)
    (hW : W ≤ M + t * n + entropy) (hm : 0 ≤ m) (hmR : m ≤ 3 * R)
    (hU : M + t * n ≤ U) (hY : Y ≤ U) (hR : R * Y ≤ U) :
    M + t * n + (1 + ℓ⁻¹) * (m * entropy) ≤ (1 + 3 * (4 * D + 2)) * U ∧
      W ≤ (2 * D + 2) * U := by
  have hy := (mul_nonneg ht.le (Nat.cast_nonneg _)).trans htn
  obtain ⟨ha, hb⟩ := entropy_rate_le hD ht htn hℓ hℓ' hS
  constructor
  · conv_rhs => rw [add_mul, one_mul]
    refine add_le_add hU ?_
    calc
      _ = m * ((1 + ℓ⁻¹) * entropy) := mul_left_comm _ _ _
      _ ≤ m * ((4 * D + 2) * Y) := mul_le_mul_of_nonneg_left hb hm
      _ ≤ 3 * R * ((4 * D + 2) * Y) := mul_le_mul_of_nonneg_right hmR (by positivity)
      _ = 3 * (4 * D + 2) * (R * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  · have h1 := ha.trans (mul_le_mul_of_nonneg_left hY (by positivity))
    linarith only [hW, hU, h1]

theorem price_terms_le (hb : 0 < b) (hb1 : b ≤ 1) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hLA : L ≤ A * (1 + K)) (ht : 0 < t) (htail : Real.exp (-K) ≤ t)
    (htn : t * n ≤ Y) (hk : k ≤ Y) (hW : W ≤ (2 * D + 2) * U)
    (hY : Y ≤ U) (hK : (1 + K) * Y ≤ U) :
    2 * scale b ^ 2 * b ^ 2 * (W + L * k + Real.exp (Angular.price D 3) * n * Real.exp (-K)) ≤
      2 * scaleSq * (2 * D + 2 + A + Real.exp (Angular.price D 3)) * U ∧
    (L + D ^ 2 / 2 * b) * k ≤ (A + D ^ 2 / 2) * U := by
  have hy := (mul_nonneg ht.le (Nat.cast_nonneg _)).trans htn
  have h1 : L * k ≤ A * U := by
    refine (mul_le_mul_of_nonneg_left hk hL).trans ?_
    refine (mul_le_mul_of_nonneg_right hLA hy).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hK hA
  have h2 : Real.exp (Angular.price D 3) * n * Real.exp (-K) ≤
      Real.exp (Angular.price D 3) * U := by
    rw [mul_assoc, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)).trans (htn.trans hY))
      (Real.exp_pos _).le
  constructor
  · rw [mul_assoc 2 (scale b ^ 2), scale_sq_mul hb, mul_assoc (2 * scaleSq)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) scaleSq_nonneg)
    linarith only [hW, h1, h2]
  · have h3 : b * k ≤ U :=
      (mul_le_mul_of_nonneg_left hk hb.le).trans ((mul_le_of_le_one_left hy hb1).trans hY)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ D ^ 2 / 2 by positivity)
    linarith only [h1, h4]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
