module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment.Start
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Target.Fee
import Mathlib.Tactic

/-! The logarithmic replacement fee is multiplied by the rare-site
probability. One of its sixty powers suffices to control the logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment

open Regime (b Small)
open Four.Closure (power)
open Five.Closure (p scale)
open Five.Exchange (Cost)
open Five.Transfer (extra)

variable {N : ℕ+} {β D t s n : ℝ} {l : ℕ}

def feePrice (A : Cost N (6*β)) (D : ℝ) :=
  p * (6144 * Repair.constant N β + D) + 6 * (extra A 1 + 1)

theorem feePrice_pos (hβ : 0 < β) (hD : 0 ≤ D) (A : Cost N (6*β)) : 0 < feePrice A D := by
  have hp := p_pos
  have hc := Repair.constant_pos N hβ
  have he := Five.Target.extra_nonneg A (by positivity)
  unfold feePrice
  positivity

variable (hβ : 0 < β) (h : Small β t) (A : Cost N (6*β))
include hβ h

theorem log_le : extra A t * t ≤ extra A 1 + 1 := by
  have ht := h.pos
  have he := Five.Target.extra_nonneg A (by positivity)
  have hl : -Real.log t * t ≤ 1 := by
    have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at hu
    rw [← le_div_iff₀ ht,one_div]
    linarith only [hu]
  rw [Five.Target.extra_eq]
  linarith only [hl,mul_le_of_le_one_right he (unit h)]

theorem rare_le : extra A t * t^60 ≤ (extra A 1 + 1) * t^power := by
  have ht := h.pos
  have he := Five.Target.extra_nonneg A (by positivity)
  have hx : t^59 ≤ t^power :=
    (pow_le_of_le_one ht.le (unit h) (by norm_num : (59:ℕ) ≠ 0)).trans (small_le h)
  rw [show t^60 = t * t^59 by ring, ← mul_assoc]
  exact mul_le_mul (log_le hβ h A) hx (by positivity) (by positivity)

theorem fee_le (hD : 0 ≤ D) (hn : 0 ≤ n) (hs : s ∈ Ito.slab (b t)) (hl : scale l t ≤ 1) :
    Pay.fee A D t s n (6*n) (3*n) l ≤ feePrice A D * t^power * n := by
  have h₁ := start_le h N hβ hn hs hl
  have h₂ := mul_le_mul_of_nonneg_left (square_le h) (mul_nonneg hD hn)
  have h₃ := mul_le_mul_of_nonneg_right (rare_le hβ h A) hn
  unfold Pay.fee feePrice
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) p_pos.le,h₃]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment
end
