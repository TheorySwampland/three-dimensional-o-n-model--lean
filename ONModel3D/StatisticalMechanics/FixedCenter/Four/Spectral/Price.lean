module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Threshold
import Mathlib.Tactic

/-! Control of the two field errors and the fixed constants in the second-moment
tail estimate for the magnetic coordinate. -/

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

theorem eventually_threshold (N : ℕ+) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ α ∈ Set.Icc (1:ℝ) 1.6, ∀ M : ℝ, u^α ≤ M →
      u^2 ≤ M/separation N ∧ 8*Real.exp 4*u^(16:ℝ) ≤ M/4 := by
  have h₁ := (Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 0.4)).const_mul (separation N)
  have h₂ := (Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 14)).const_mul (32*Real.exp 4)
  rw [mul_zero] at h₁ h₂
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1)),
    h₁.eventually_le_const one_pos,h₂.eventually_le_const one_pos] with u hu hu' ht hs α ha M hM
  change 0 < u at hu
  have hm := (Real.rpow_le_rpow_of_exponent_ge hu hu' ha.2).trans hM
  have hm' := (Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num : (1.6:ℝ) ≤ 2)).trans hm
  constructor
  · rw [le_div_iff₀ (zero_lt_one.trans_le (separation_ge N)), ← Real.rpow_natCast u 2,
      show ((2:ℕ):ℝ) = 0.4 + 1.6 by norm_num, Real.rpow_add hu]
    linarith only [hm, mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hu.le 1.6)]
  rw [show (16:ℝ) = 14 + 2 by norm_num, Real.rpow_add hu]
  linarith only [hm', mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hu.le 2)]

def readingPrice (N : ℕ+) (C : ℝ) :=
  2 + 52 * response N^2 * 16 * (C+1) * separation N ^ 2

theorem reading_price (hC : 0 < C) (hL : 1 ≤ L) (hc : 2*readingPrice N C ≤ L)
    (hp : 0 < p) (hm : 0 < M) (hm' : M ≤ 1) :
    2*p + 52*response N^2 * (16*((C+1)*L^2*p)/(M/separation N)^2) ≤ L^30*p/M^2 := by
  have hs : 0 < separation N := zero_lt_one.trans_le (separation_ge N)
  have hc' : readingPrice N C ≤ L :=
    (by unfold readingPrice; linarith only [show
      0 ≤ 52 * response N^2 * 16 * (C+1) * separation N ^ 2 by positivity] :
        readingPrice N C ≤ 2*readingPrice N C).trans hc
  have hf : readingPrice N C * L^2 ≤ L^30 := by
    refine (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL (by norm_num)
  have ht : M^2 ≤ L^2 := pow_le_pow_left₀ hm.le (hm'.trans hL) _
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf hp.le) (sq_nonneg _))
  unfold readingPrice
  field_simp
  linarith only [ht]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
