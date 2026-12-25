module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.Field.GeomSum

/-! The sum over the orders of the bounds before the first report, positive/controller.md (1).
The factorials of the high orders pay for the powers of the order and of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint

open Finset

/-- The factorial of a high order pays for the power of the order. -/
theorem high_order_le {v : ℝ} {r : ℕ} (hr : 1 ≤ r) (hv : (r:ℝ) ^ (-0.03 : ℝ) ≤ v)
    (h : 4 * Real.exp 1 ≤ (r:ℝ) ^ (0.14 : ℝ)) :
    (r:ℝ) ^ (0.4 * (r:ℝ)) / (Real.sqrt r.factorial * v^r) ≤ (1/2) ^ r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h₁ : (r:ℝ) ^ r ≤ Real.exp 1 ^ r * r.factorial := by
    have h₂ := Real.pow_div_factorial_le_exp (r:ℝ) hr'.le r
    rw [div_le_iff₀ (by positivity)] at h₂
    rwa [← Real.exp_natCast_mul,mul_one]
  have hv' : 0 < v := (Real.rpow_pos_of_pos hr' _).trans_le hv
  have hs : 0 < Real.sqrt r.factorial * v^r := by positivity
  rw [div_le_iff₀ hs]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  have h₃ : ((r:ℝ) ^ (0.4 * (r:ℝ))) ^ 2 = ((r:ℝ) ^ (0.8 : ℝ)) ^ r := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hr'.le,← Real.rpow_natCast _ r,← Real.rpow_mul hr'.le]
    congr 1
    push_cast
    ring
  have h₄ : ((1/2 : ℝ) ^ r * (Real.sqrt r.factorial * v^r)) ^ 2 =
      (1/4) ^ r * (v^2) ^ r * r.factorial := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul,mul_comm r 2,pow_mul,← pow_mul v,
      mul_comm r 2,pow_mul v]
    norm_num
    ring
  rw [h₃,h₄]
  have h₅ : ((r:ℝ) ^ (-0.03 : ℝ)) ^ 2 ≤ v^2 := pow_le_pow_left₀ (by positivity) hv 2
  have h₆ : (r:ℝ) ^ (0.8 : ℝ) * Real.exp 1 ≤ 1/4 * v^2 * r := by
    have h₇ : (r:ℝ) ^ (0.8 : ℝ) * (r:ℝ) ^ (0.14 : ℝ) = ((r:ℝ) ^ (-0.03 : ℝ)) ^ 2 * r := by
      rw [← Real.rpow_add hr',← Real.rpow_natCast,← Real.rpow_mul hr'.le]
      nth_rw 3 [← Real.rpow_one (r:ℝ)]
      rw [← Real.rpow_add hr']
      norm_num
    have h₈ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (r:ℝ) ^ (0.8 : ℝ))
    rw [h₇] at h₈
    have h₉ := mul_le_mul_of_nonneg_right h₅ hr'.le
    linarith
  have h₇ := pow_le_pow_left₀ (by positivity) h₆ r
  rw [mul_pow,mul_pow,mul_pow] at h₇
  have h₈ : 0 < Real.exp 1 ^ r := by positivity
  have h₉ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1/4 : ℝ) ^ r * (v^2) ^ r)
  refine le_of_mul_le_mul_right ?_ h₈
  linarith

/-- The sum over all orders. -/
theorem initial_sum {b : ℕ → ℝ} {x v p q : ℝ} {L J : ℕ} (hL : 1 ≤ L) (hx : 0 ≤ x) (hv : 0 < v)
    (hxv : x / v ≤ 1/2) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hlow : ∀ r, 1 ≤ r → r < L → b r ≤ x^r * p)
    (hhigh : ∀ r, L ≤ r → r ≤ J → b r ≤ (r:ℝ) ^ (0.4 * (r:ℝ)) * q)
    (hr : ∀ r, L ≤ r → r ≤ J → (r:ℝ) ^ (-0.03 : ℝ) ≤ v ∧ 4 * Real.exp 1 ≤ (r:ℝ) ^ (0.14 : ℝ)) :
    ∑ r ∈ range (J+1), b r / (Real.sqrt r.factorial * v^r) ≤
      b 0 + 2 * (x/v) * p + 2 * (1/2)^L * q := by
  have hy : 0 ≤ x/v := div_nonneg hx hv.le
  have h₁ (r : ℕ) (h : r ∈ range J) : b (r+1) / (Real.sqrt (r+1).factorial * v^(r+1)) ≤
      x/v * p * (1/2)^r + (if L ≤ r+1 then (1/2)^(r+1) else 0) * q := by
    have hrJ : r+1 ≤ J := mem_range.mp h
    have hf : 1 ≤ Real.sqrt (r+1).factorial :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (r+1).factorial_pos)
    split_ifs with h₂
    · have h₃ := hr (r+1) h₂ hrJ
      have h₄ := high_order_le (by omega) h₃.1 h₃.2
      have h₅ : b (r+1) / (Real.sqrt (r+1).factorial * v^(r+1)) ≤ (1/2)^(r+1) * q := by
        refine (div_le_div_of_nonneg_right (hhigh _ h₂ hrJ) (by positivity)).trans ?_
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right h₄ hq
      have h₆ : 0 ≤ x/v * p * (1/2)^r := by positivity
      linarith
    · have h₃ : b (r+1) / (Real.sqrt (r+1).factorial * v^(r+1)) ≤ (x/v)^(r+1) * p := by
        rw [div_le_iff₀ (by positivity)]
        have h₄ : (x/v)^(r+1) * p * (Real.sqrt (r+1).factorial * v^(r+1)) =
            x^(r+1) * p * Real.sqrt (r+1).factorial := by
          rw [div_pow]
          field_simp
        rw [h₄]
        exact (hlow _ (by omega) (by omega)).trans
          (le_mul_of_one_le_right (by positivity) hf)
      have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxv r) (mul_nonneg hy hp)
      rw [zero_mul,add_zero]
      refine h₃.trans (le_trans (le_of_eq ?_) h₄)
      ring
  rw [sum_range_succ']
  have h₂ := sum_le_sum h₁
  have h₃ : ∑ r ∈ range J, ((1:ℝ)/2)^r ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have h₄ : (0:ℝ) ≤ (1/2)^J := by positivity
    have h₅ : (((1:ℝ)/2)^J - 1) / (1/2 - 1) = 2 * (1 - (1/2)^J) := by ring
    linarith
  have h₄ : ∑ r ∈ range J, (if L ≤ r+1 then ((1:ℝ)/2)^(r+1) else 0) ≤ 2 * (1/2)^L := by
    have h₅ : ∑ r ∈ range J, (if L ≤ r+1 then ((1:ℝ)/2)^(r+1) else 0) ≤
        ∑ r ∈ range J, ((1:ℝ)/2)^L * (if L ≤ r+1 then (1/2)^(r+1-L) else 0) := by
      refine sum_le_sum fun r _ => ?_
      split_ifs with h
      · rw [← pow_add,Nat.add_sub_cancel' h]
      · simp
    refine h₅.trans ?_
    rw [← mul_sum,← sum_filter,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h₆ : ∑ r ∈ range J with L ≤ r+1, ((1:ℝ)/2)^(r+1-L) =
        ∑ r ∈ ({r ∈ range J | L ≤ r+1}).image (fun r => r+1-L), ((1:ℝ)/2)^r := by
      rw [sum_image]
      intro r hr r' hr' h
      simp only [coe_filter,Set.mem_ofPred_eq] at hr hr' h
      omega
    rw [h₆]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range J) (fun r hr => ?_)
      fun _ _ _ => by positivity) h₃
    simp only [mem_image,mem_filter,mem_range] at hr ⊢
    omega
  rw [sum_add_distrib,← mul_sum,← sum_mul] at h₂
  have h₅ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hy hp)
  have h₆ := mul_le_mul_of_nonneg_right h₄ hq
  have h₇ : b 0 / (Real.sqrt (0:ℕ).factorial * v^0) = b 0 := by simp
  rw [h₇]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint
end
