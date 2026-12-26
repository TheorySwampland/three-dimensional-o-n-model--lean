module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Positivity

/-! A positive single-site series and its finite sections, including the
derivative at zero and the logarithmic derivative of the omitted part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set Polynomial

local notation "U" => Set.Icc (0 : ℝ) 1

def sectionPoly (a : ℕ → ℝ) (K : ℕ) : ℝ[X] :=
  ∑ n ∈ Finset.range (K+1), C (a n) * X ^ n

def low (a : ℕ → ℝ) (K : ℕ) (x : ℝ) := (sectionPoly a K).eval x

def lowSlope (a : ℕ → ℝ) (K : ℕ) (x : ℝ) := (sectionPoly a K).derivative.eval x

theorem low_eq (a : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    low a K x = ∑ n ∈ Finset.range (K+1), a n * x ^ n := by
  simp only [low, sectionPoly, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C]

theorem lowSlope_eq (a : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    lowSlope a K x = ∑ n ∈ Finset.range (K+1), a n * n * x ^ (n-1) := by
  simp only [lowSlope, sectionPoly, derivative_sum, derivative_C_mul, derivative_X_pow,
    eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, mul_assoc]

theorem low_degree (a : ℕ → ℝ) (K : ℕ) : (sectionPoly a K).natDegree ≤ K := by
  refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow n).trans_le (Finset.mem_range_succ_iff.mp hn))

theorem low_regular (a : ℕ → ℝ) (K : ℕ) : Regular (low a K) (lowSlope a K) :=
  ⟨fun x _ => ((sectionPoly a K).derivative.hasDerivAt x).continuousAt.continuousWithinAt,
    fun x _ => ((sectionPoly a K).hasDerivAt x).hasDerivWithinAt⟩

theorem low_zero (a : ℕ → ℝ) (K : ℕ) : low a K 0 = a 0 := by
  rw [low_eq, Finset.sum_eq_single_of_mem 0 (by simp), pow_zero, mul_one]
  exact fun n _ hn => by rw [zero_pow hn, mul_zero]

/-- Values and first derivatives represented by the same nonnegative coefficients. -/
structure Expansion (a : ℕ → ℝ) (A A' : ℝ → ℝ) : Prop where
  pos : ∀ n, 0 ≤ a n
  value : ∀ x ∈ U, HasSum (fun n => a n * x ^ n) (A x)
  slope : ∀ x ∈ U, HasSum (fun n => a n * n * x ^ (n-1)) (A' x)

namespace Expansion

variable {a : ℕ → ℝ} {A A' : ℝ → ℝ}

theorem at_zero (h : Expansion a A A') : A 0 = a 0 := by
  have he := h.value 0 (left_mem_Icc.mpr zero_le_one)
  rw [← he.tsum_eq, tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]), pow_zero, mul_one]

theorem low_le (h : Expansion a A A') (K : ℕ) {x : ℝ} (hx : x ∈ U) : low a K x ≤ A x := by
  rw [low_eq, ← (h.value _ hx).tsum_eq]
  exact (h.value _ hx).summable.sum_le_tsum _ fun n _ => mul_nonneg (h.pos n) (pow_nonneg hx.1 _)

/-- Above the degree cutoff the slope minus a bounded multiple of the value
is termwise nonnegative. -/
theorem low_adjusted (h : Expansion a A A') (K : ℕ) {x m : ℝ} (hx : x ∈ U)
    (hk : m ≤ K) :
    lowSlope a K x - m * low a K x ≤ A' x - m * A x := by
  have he := (h.slope x hx).sub ((h.value x hx).mul_left m)
  rw [lowSlope_eq, low_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← he.tsum_eq]
  refine he.summable.sum_le_tsum _ fun n hn => sub_nonneg.mpr ?_
  have hn' : K < n := Nat.lt_of_not_ge (fun hle => hn (Finset.mem_range_succ_iff.mpr hle))
  have hn0 : 1 ≤ n := by omega
  have hw : x ^ n ≤ x ^ (n-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn0, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx.1 _) hx.2
  have hn1 : m ≤ (n:ℝ) := hk.trans (by exact_mod_cast hn'.le)
  rw [mul_left_comm m, mul_assoc (a n) (n:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hn1 hw (pow_nonneg hx.1 _) (Nat.cast_nonneg _)) (h.pos _)

end Expansion

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
