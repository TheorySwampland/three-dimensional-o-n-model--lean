module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Scale
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two small terms in growth/long.md (4) and (2). All constants
precede the choice of the segment length k. The eventual estimates are
uniform in the outer exponent and in the previous intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget Filter Finset
open scoped Topology

/-- The first retained distance from the current sublevel, in binary steps. -/
def delay (ξ : ℝ) (k : ℕ) := ⌈ξ * k⌉₊

/-- The normal-density cost and the loss in the time comparison. -/
def markCost (B ε : ℝ) (k : ℕ) : ℝ :=
  B * (k : ℝ) ^ 2 * (2 : ℝ) ^ (ε * k)

/-- The geometric series after paying the shift by at most D levels. -/
def shellTail (C ξ : ℝ) (D ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ ((D : ℝ) + C / 2) * (((2 : ℝ) ^ (-ξ)) ^ ℓ / (1 - (2 : ℝ) ^ (-ξ)))

variable {X : ℕ → ℝ} {C ξ τ ε A B : ℝ} {D ℓ j k v : ℕ}

theorem markCost_nonneg (hB : 0 ≤ B) (ε : ℝ) (k : ℕ) : 0 ≤ markCost B ε k := by
  unfold markCost
  positivity

theorem delay_le (hξ : ξ ≤ 1) (k : ℕ) : delay ξ k ≤ k :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hξ)

theorem eventually_delay (hξ : 0 < ξ) (j₀ : ℕ) :
    ∀ᶠ k in atTop, j₀ < delay ξ k := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (j₀ / ξ)]
    with k hk
  exact Nat.add_one_le_ceil_iff.mpr ((div_lt_iff₀' hξ).mp hk)

theorem sum_shell_le (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hξ : 0 < ξ) (hjv : j ≤ v) (D ℓ : ℕ) :
    (∑ t ∈ Ico ℓ (j + 1),
      (2 : ℝ) ^ (-(t : ℝ)) * profile X v ξ ℓ (j - t - D)) ≤
      shellTail C ξ D ℓ * profile X v ξ ℓ j := by
  refine (sum_le_sum fun t ht => shell_le_profile hX hg hξ.le hjv
    (Nat.le_of_lt_succ (mem_Ico.mp ht).2) D ℓ).trans ?_
  rw [← sum_mul, ← mul_sum, shellTail]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (geom_sum_Ico_le_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hξ)))
    (by positivity)) (profile_pos hX _ _ _ _).le

/-- The loss 2^(εk) is absorbed by the tail beginning at ceil(ξk).
The slack ε < ξ²/2 of the manuscript more than suffices. -/
theorem eventually_markCost (hξ : 0 < ξ) (hε : ε < ξ ^ 2) (hB : 0 ≤ B)
    (C : ℝ) (D : ℕ) :
    ∀ᶠ k in atTop, markCost B ε k * shellTail C ξ D (delay ξ k) ≤ 1 / 2 := by
  have hd := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hξ))
  let K := B * (2 : ℝ) ^ ((D : ℝ) + C / 2) / (1 - (2 : ℝ) ^ (-ξ))
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (sub_neg.mpr hε)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) hq).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hdel : ξ * k ≤ (delay ξ k : ℝ) := Nat.le_ceil _
  have he : ((2 : ℝ) ^ (-ξ)) ^ (delay ξ k) ≤ (2 : ℝ) ^ (-(ξ ^ 2) * k) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [mul_le_mul_of_nonneg_left hdel hξ.le])
  refine le_trans ?_ (le_of_lt hk)
  change markCost B ε k * shellTail C ξ D (delay ξ k) ≤
    K * ((k : ℝ) ^ 2 * ((2 : ℝ) ^ (ε - ξ ^ 2)) ^ k)
  unfold shellTail
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he hd.le) (by positivity : 0 ≤ (2 : ℝ) ^ ((D : ℝ) + C / 2)))
    (markCost_nonneg hB ε k)).trans_eq ?_
  unfold K markCost
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    sub_eq_add_neg ε, add_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2) (ε * k) _]
  ring

/-- The reserve is compared to the true inner mass using only sliding. -/
theorem reserve_le (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hkv : k ≤ v) (τ : ℝ) :
    (2 : ℝ) ^ (-(1 - τ / 2) * k) ≤
      (2 : ℝ) ^ (C / 2) * (2 : ℝ) ^ (τ / 2 * k) * rootMass X v k := by
  refine (le_mul_of_one_le_right (by positivity) (rootMass_lower hX hg hkv)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

/-- Large k absorbs both the reserve and any fixed prefactor in the
bound at the last sublevel. -/
theorem eventually_close (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hξ : 0 < ξ) (hτ : 4 * ξ ≤ τ) (hA : 0 ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ v, k ≤ v →
      (2 : ℝ) ^ (-(1 - τ / 2) * k) + 2 * A * profile X v ξ (delay ξ k) k ≤
      (2 : ℝ) ^ (τ * k) * rootMass X v k := by
  have hτ' : 0 < τ / 2 := by linarith only [hξ, hτ]
  have ht := tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hτ')
  filter_upwards [ht.eventually_ge_atTop ((2 : ℝ) ^ (C / 2) + 4 * A)] with k hk
  intro v hkv
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at hk
  have hd : (delay ξ k : ℝ) < ξ * k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb : (2 : ℝ) ^ (ξ * k + delay ξ k) ≤ 2 * (2 : ℝ) ^ (τ / 2 * k) := by
    suffices (2 : ℝ) ^ (ξ * k + delay ξ k) ≤ (2 : ℝ) ^ (1 + τ / 2 * k) by
      rwa [Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 _, Real.rpow_one] at this
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hd, mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg (α := ℝ) k)]
  have hp := (rootMass_pos hX v k).le
  calc
    _ ≤ (2 : ℝ) ^ (C / 2) * (2 : ℝ) ^ (τ / 2 * k) * rootMass X v k +
        2 * A * (2 * (2 : ℝ) ^ (τ / 2 * k) * rootMass X v k) :=
      add_le_add (reserve_le hX hg hkv τ) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb hp) (by positivity))
    _ = ((2 : ℝ) ^ (C / 2) + 4 * A) * (2 : ℝ) ^ (τ / 2 * k) * rootMass X v k := by ring
    _ ≤ (2 : ℝ) ^ (τ / 2 * k) * (2 : ℝ) ^ (τ / 2 * k) * rootMass X v k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) hp
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show τ / 2 * k + τ / 2 * k = τ * k by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
