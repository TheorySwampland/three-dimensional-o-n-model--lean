module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Power comparison for a detector. The loss in changing the local
test into a genuine bond can be chosen after the polynomial order of
the magnetic normalization is known. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open Filter
open scoped Topology

theorem choose_exponent {ρ : ℝ} (hρ : ρ < 3) (k : ℕ) :
    ∃ s δ : ℝ, s < 3 ∧ 0 < δ ∧ δ < 1 ∧ 0 < s * (1 - δ) - k * δ - ρ := by
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hρ (by norm_num : (0:ℝ) < 3))
  obtain ⟨hρs, hs₀⟩ := max_lt_iff.mp hs
  have hd : 0 < s + k := by positivity
  obtain ⟨δ, hδ, h⟩ := exists_between
    (lt_min zero_lt_one (div_pos (sub_pos.mpr hρs) hd))
  exact ⟨s, δ, hs', hδ, h.trans_le (min_le_left ..), by
    linarith only [(lt_div_iff₀ hd).mp (h.trans_le (min_le_right ..))]⟩

theorem cubic_lt_dyadic {c s : ℝ} (hc : 0 < c) (hs : s < 3) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n + 1 : ℝ)^3 < c * ((2:ℝ)^n) ^ (3 - s) := by
  let r := (2:ℝ) ^ (3 - s)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hs)
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 3 hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (K*r)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hc)] with n hn
  change K*r * (((n+1 : ℕ) : ℝ)^3 / r^(n+1)) < c at hn
  rw [← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) _),
    Nat.cast_add, Nat.cast_one, pow_succ r n] at hn
  change _ < c * r^n
  exact lt_of_mul_lt_mul_right (by linarith only [hn]) (zero_lt_one.trans hr).le

theorem power_loss {R A t v M C δ s : ℝ} {k : ℕ}
    (hR : 0 < R) (hA : 0 < A) (hk : 1 ≤ A * R^k) (ht : 0 ≤ t) (ht' : t ≤ R^(-s) * A)
    (hv : 0 ≤ v) (hv' : v ≤ M) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1) :
    C * v^δ * t^(1-δ) ≤ C * M^δ * R^(-(s * (1-δ) - (k:ℝ)*δ)) * A := by
  have ha : A^(1-δ) ≤ A * R^((k:ℝ)*δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hA, Real.rpow_one, Real.rpow_neg_eq_inv_rpow,
      Real.rpow_natCast_mul hR.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      ((inv_le_iff_one_le_mul₀' hA).mpr hk) hδ.le) hA.le
  have hb := Real.rpow_le_rpow ht ht' (sub_nonneg.mpr hδ'.le)
  rw [Real.mul_rpow (by positivity) hA.le, ← Real.rpow_mul hR.le] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hv' hδ.le) hC)
    hb' (by positivity) (mul_nonneg hC (Real.rpow_nonneg (hv.trans hv') _))).trans_eq ?_
  rw [show -(s * (1-δ) - (k:ℝ)*δ) = -s*(1-δ) + (k:ℝ)*δ by ring, Real.rpow_add hR]
  ring

theorem small_loss {c ρ s δ : ℝ} {k : ℕ} (hc : 0 < c)
    (hs : 0 < s * (1 - δ) - k * δ - ρ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * ((2:ℝ)^n)^(-(s * (1-δ) - (k:ℝ)*δ)) <
      c * ((2:ℝ)^n)^(-ρ) := by
  have h := ((tendsto_rpow_neg_atTop hs).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).const_mul K
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hc)] with n hn
  have hR : 0 < (2:ℝ)^n := by positivity
  rw [show -(s * (1-δ) - (k:ℝ)*δ) = -(s * (1-δ) - (k:ℝ)*δ - ρ) + -ρ by ring,
    Real.rpow_add hR, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hn (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
