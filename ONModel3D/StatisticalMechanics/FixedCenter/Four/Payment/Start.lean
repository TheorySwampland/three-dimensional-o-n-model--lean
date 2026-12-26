module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment.Turn
import Mathlib.Tactic

/-! The scale restriction cancels the amplification in the initial
repair estimate. Two powers of the time cover the spatial scale factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment

open Regime (b C Small)
open Four.Closure (power)
open Five.Closure (p scale)

variable {N : ℕ+} {β t s n : ℝ} {l : ℕ} (h : Small β t)
include h

theorem scale_le (hl : scale l t ≤ 1) : (4:ℝ)^l * t^2 ≤ 1 := by
  have ht := h.pos
  have he : 2^l * t ≤ scale l t := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_mul_of_one_le_left ht.le (by linarith only [Five.Closure.p_gt])
  have hp := pow_le_one₀ (show 0 ≤ (2:ℝ)^l * t by positivity) (he.trans hl) (n := 2)
  rw [mul_pow,← pow_mul,mul_comm l,pow_mul] at hp
  norm_num at hp
  exact hp

theorem damage_le (hs : s ∈ Ito.slab (b t)) :
    (b t)^2 * Damage.scale (C β t) s ≤ 1024 := by
  have hb := h.time
  have hp := (half_pos hb).trans_le hs.1
  have hC := center_nonneg h
  have hx : b t * (1/s) ≤ 2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
    linarith only [hs.1]
  have hy : b t * (1+C β t+1/s) ≤ 4 := by
    rw [mul_add,mul_add,mul_one]
    linarith only [h.unit,center_time h,hx]
  have hz := pow_le_pow_left₀ (by positivity) hy 2
  unfold Damage.scale
  linarith only [hz]

theorem root_power_le : Real.sqrt (t^60) ≤ t^2 * (b t)^2 * t^power := by
  have ht := h.pos
  have he : t^60 = (t^30)^2 := by ring
  rw [he, Real.sqrt_sq (by positivity)]
  calc
    _ ≤ t^5 := pow_le_pow_of_le_one ht.le (unit h) (by norm_num)
    _ = t^2 * t^2 * t := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le (time_le h) 2) (sq_nonneg t)) (small_le h) ht.le (by positivity)

theorem start_scale (hs : s ∈ Ito.slab (b t)) (hl : scale l t ≤ 1) :
    (4:ℝ)^l * Damage.scale (C β t) s * Real.sqrt (t^60) ≤ 1024 * t^power := by
  have ht := h.pos
  have hd := Repair.scale_nonneg (C β t) s
  refine (mul_le_mul_of_nonneg_left (root_power_le h) (by positivity :
    0 ≤ (4:ℝ)^l * Damage.scale (C β t) s)).trans ?_
  have hu := mul_le_mul (scale_le h hl) (damage_le h hs)
    (mul_nonneg (sq_nonneg _) hd) zero_le_one
  rw [one_mul] at hu
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hu
    (Real.rpow_nonneg ht.le power))

theorem start_le (N : ℕ+) (hβ : 0 < β) (hn : 0 ≤ n)
    (hs : s ∈ Ito.slab (b t)) (hl : scale l t ≤ 1) :
    4^l * Pay.start N β t s (6*n) ≤ 6144 * Repair.constant N β * t^power * n := by
  have hc := Repair.constant_pos N hβ
  unfold Pay.start
  linarith only [mul_le_mul_of_nonneg_left (start_scale h hs hl)
    (mul_nonneg hc.le hn)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment
end
