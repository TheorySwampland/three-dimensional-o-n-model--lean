module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Visit
import Mathlib.Tactic.FieldSimp

/-! Identify the retained positive logarithmic slope with the positive part
of the derivative of the truncated conditional ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set
open Angular (Z coeff slope)

local notation "U" => Set.Icc (0 : ℝ) 1

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {D : ℝ}

def numerator (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (K+1), coeff u v J t w i n *
    (n * w i ^ (n-1) - slope u v J 0 w i * w i ^ n)

theorem good_eq (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (K : ℕ) :
    good u v J t w i K = max 0 (numerator u v J t w i K / Z u v J t w) := rfl

theorem continuous_good (h : Network u v J D) (t : E → ℝ) (i : V) (K : ℕ) :
    Continuous (fun w => good u v J t w i K) := by
  refine continuous_const.max (Continuous.div (continuous_finsetSum _ fun n _ => ?_)
    (Angular.continuous_Z _ _ _ _) (fun w => (Angular.Z_pos h _ w).ne'))
  exact (Angular.continuous_coeff h t i n).mul
    ((continuous_const.mul ((continuous_apply i).pow _)).sub
      ((Angular.continuous_slope h 0 i).mul ((continuous_apply i).pow _)))

theorem continuous_gain (h : Network u v J D) (t : E → ℝ) (i : V) :
    Continuous (fun w => gain u v J t w i) :=
  (Angular.continuous_slope h t i).sub (Angular.continuous_slope h 0 i)

namespace Slice

variable (S : Slice V E) (t : E → ℝ) {w : V → ℝ}

theorem low_diff (w : V → ℝ) (K : ℕ) (r : ℝ) :
    lowSlope (S.coeffs t w) K r - S.grad 0 w r * low (S.coeffs t w) K r =
      S.d S.i * S.constant t w * numerator S.u S.v S.J t (line S.d w S.i r) S.i K := by
  rw [lowSlope_eq, low_eq, numerator, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [grad, coeffs, series, line, Angular.coeff_update, Function.update_self]
  cases n with
  | zero => simp; ring
  | succ n => rw [Nat.succ_sub_one, mul_pow, mul_pow, pow_succ, pow_succ]; ring

theorem rateLow_eq (hw : w ∈ Icc 0 S.d) (K : ℕ) (r : ℝ) :
    S.d S.i * good S.u S.v S.J t (line S.d w S.i r) S.i K * S.ratioShift t w r =
      max 0 (S.rateLow t w K r) := by
  rw [good_eq, mul_max_of_nonneg _ _ (S.box.pos S.i).le, mul_zero,
    max_mul_of_nonneg _ _ (S.ratioShift_pos t hw r).le, zero_mul]
  refine congrArg (max 0) ?_
  rw [rateLow, rate, S.low_diff, ratioShift, quotient, num, part]
  have h := Angular.Z_pos S.net t (line S.d w S.i r)
  field_simp

theorem keep (hw : w ∈ Icc 0 S.d) {K : ℕ} (hk : S.D ^ 2 / 2 ≤ K) {r : ℝ} (hr : r ∈ U) :
    0 ≤ good S.u S.v S.J t (line S.d w S.i r) S.i K ∧
      good S.u S.v S.J t (line S.d w S.i r) S.i K ≤ gain S.u S.v S.J t (line S.d w S.i r) S.i :=
  (S.shifted_cut t hw hk).keep (S.box.pos _) hr (S.rateLow_eq t hw K r) (S.rateShift_eq t w r)

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
