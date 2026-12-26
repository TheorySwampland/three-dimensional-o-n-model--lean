module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Low
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit
import Mathlib.Tactic

/-! Uniform spacing of the block radii and absorption of fixed constants by
the slack parameter throughout the large-magnetization window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

open Domination (block cell card_cube Carried size_sq exists_cube_weight block_full)
open Compare (continuous_coordinate abs_coordinate_le response)

open Filter
open Upper (probability slack)
open scoped Topology
variable {u α L : ℝ}

theorem probability_bounds (hu : 0 < u) (hu' : u ≤ 1/8) (ha : α ∈ Set.Icc (1:ℝ) 1.6) :
    0 < probability u α ∧ probability u α ≤ 1/2 ∧
      u^(12:ℝ) ≤ probability u α ∧ probability u α ≤ u^(9:ℝ) := by
  have hu1 : u ≤ 1 := by linarith
  have hb : probability u α ≤ u^(9:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith only [ha.2])
  refine ⟨Real.rpow_pos_of_pos hu _, hb.trans ?_,
    Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith only [ha.1]), hb⟩
  have := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num : (1:ℝ) ≤ 9)
  rw [Real.rpow_one] at this
  linarith

theorem eventually_fits (hu : 0 < u) : ∀ᶠ k : ℕ in atTop, ∀ {p : ℝ}, u^(12:ℝ) ≤ p →
    ∀ {R : ℕ}, p*(R:ℝ)^2 ≤ 1 → R ≤ 2^(k+2) := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((u^(12:ℝ))⁻¹)
  filter_upwards [eventually_ge_atTop n] with k hk p hp R hR
  have hb : n ≤ 2 ^ (k+2) :=
    hk.trans ((Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hr : (R:ℝ) ≤ ((R:ℝ)^2) := by
    exact_mod_cast Nat.le_self_pow two_ne_zero R
  have hc : (R:ℝ)^2 ≤ (u^(12:ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans hR
  exact (Nat.cast_le.mp (hr.trans (hc.trans hn))).trans hb

theorem eventually_small_exp (hC : 0 < C) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, Real.exp (-(slack u/(32*C))) ≤ u^(12:ℝ) := by
  have h₀ := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 0.0001)
  filter_upwards [self_mem_nhdsWithin, h₀.eventually_const_le
    (show -(1/(12*32*C)) < 0 by exact neg_neg_of_pos (by positivity))] with u hu hl
  change 0 < u at hu
  rw [← Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hu _), Real.log_exp,
    Real.log_rpow hu, slack, Real.rpow_neg hu.le]
  field_simp at hl ⊢
  linarith only [hl]

theorem eventually_large (C : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, 2*C ≤ slack u := by
  have h₀ := (Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 0.0001)).const_mul (2*C)
  rw [mul_zero] at h₀
  filter_upwards [self_mem_nhdsWithin, h₀.eventually_le_const one_pos] with u hu hc
  change 0 < u at hu
  rw [slack, Real.rpow_neg hu.le, ← one_div, le_div_iff₀ (by positivity)]
  exact hc

theorem eventually_price (hD : 0 < D) : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ {p : ℝ}, u^(12:ℝ) ≤ p →
    2*D * p^(1 - (0.000001:ℝ)) ≤ slack u * p := by
  have h₀ := (Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 0.000088)).const_mul (2*D)
  rw [mul_zero] at h₀
  filter_upwards [self_mem_nhdsWithin, h₀.eventually_le_const one_pos] with u hu hd p hp
  change 0 < u at hu
  have hp' := (Real.rpow_pos_of_pos hu _).trans_le hp
  have hc : 2*D * p^(-(0.000001:ℝ)) ≤ slack u := by
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu _) hp (by norm_num :
        -(0.000001:ℝ) ≤ 0)) (by positivity : 0 ≤ 2*D)).trans ?_
    rw [← Real.rpow_mul hu.le, slack, Real.rpow_neg hu.le, ← one_div,
      le_div_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hu]
    norm_num at hd ⊢
    exact hd
  rw [sub_eq_add_neg, add_comm, Real.rpow_add hp', Real.rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hp'.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
