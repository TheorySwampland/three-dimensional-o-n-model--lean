module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Transfer
import Mathlib.Tactic

/-! Uniform use of the sparse-record bound above the magnetic threshold.
Only the first two powers of the slack are needed for the tail estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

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

open Variance (chance chance_mono chance_add chance_const_mul tame_test tame_const)
open Upper (tail atypical)
variable {B r M q : ℝ}

theorem slack_ge (hu : 0 < u) (hu' : u ≤ 1) : 1 ≤ slack u :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu' (by norm_num)

theorem eventually_log : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ {p : ℝ}, u^(12:ℝ) ≤ p → p ≤ 1 →
    Real.log (2/p)^2 ≤ slack u := by
  have he : (0:ℝ) < 0.00005 := by norm_num
  have ht := ((Five.Schedule.pow_zero he).const_mul (Real.log 2)).sub
    ((tendsto_log_mul_rpow_nhdsGT_zero he).const_mul 12)
  simp only [mul_zero, sub_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const one_pos] with u hu ht p hp hp'
  change 0 < u at hu
  have h₀ := (Real.rpow_pos_of_pos hu _).trans_le hp
  have hm := Real.log_le_log (Real.rpow_pos_of_pos hu _) hp
  rw [Real.log_rpow hu] at hm
  have h₁ : 0 ≤ Real.log (2/p) := Real.log_nonneg
    ((one_le_div h₀).mpr (by linarith only [hp']))
  have h₂ : Real.log (2/p) ≤ u^(-(0.00005:ℝ)) := by
    rw [Real.rpow_neg hu.le, ← one_div, le_div_iff₀ (by positivity), Real.log_div two_ne_zero h₀.ne']
    linarith only [ht, mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hu.le 0.00005)]
  refine (pow_le_pow_left₀ h₁ h₂ 2).trans_eq ?_
  rw [slack, ← Real.rpow_mul_natCast hu.le]
  norm_num

theorem threshold_four (hu : 0 < u) (hu' : u ≤ 1) (hp' : p ≤ u^(9:ℝ))
    (hl : Real.log (2/p)^2 ≤ slack u) (hr : u^2 ≤ r) :
    p * Real.log (2/p)^2 ≤ r^4 := by
  calc p * Real.log (2/p)^2
    _ ≤ u^(9:ℝ) * slack u := mul_le_mul hp' hl (sq_nonneg _) (Real.rpow_nonneg hu.le _)
    _ ≤ (u^2)^4 := by
      rw [slack, ← Real.rpow_add hu, ← pow_mul, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num)
    _ ≤ r^4 := pow_le_pow_left₀ (sq_nonneg _) hr _

theorem fourth_power (hu : 0 < u) (hu' : u ≤ 1) (hp : u^(12:ℝ) ≤ p)
    (hl : Real.log (2/p)^2 ≤ slack u) (hC : 0 < C) (hr : u^2 ≤ r) (hr' : r ≤ 1) :
    C*p*r^(-(6-4*(0.49999:ℝ))) * Real.log (2/p)^2 + u^(12:ℝ) ≤
      (C+1)*slack u^2 * p / r^4 := by
  have hp₀ := (Real.rpow_pos_of_pos hu _).trans_le hp
  have hr₀ := (pow_pos hu 2).trans_le hr
  have h₁ : r^(-(6-4*(0.49999:ℝ))) * r^4 ≤ slack u := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_add hr₀]
    refine (Real.rpow_le_rpow_of_nonpos (pow_pos hu 2) hr (by norm_num)).trans ?_
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num)
  rw [le_div_iff₀ (by positivity), add_mul]
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ hl (sq_nonneg _) (zero_le_one.trans (slack_ge hu hu')))
    (mul_nonneg hC.le hp₀.le)
  have h₃ : u^(12:ℝ) * r^4 ≤ slack u ^ 2 * p :=
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr₀.le hr')).trans hp).trans
      (le_mul_of_one_le_left hp₀.le (one_le_pow₀ (slack_ge hu hu')))
  linarith only [h₂,h₃]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
