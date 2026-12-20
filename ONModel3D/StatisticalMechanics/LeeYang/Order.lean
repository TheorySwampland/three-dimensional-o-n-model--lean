module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The order of vanishing at zero and the local quadratic bound for a
nonnegative polynomial, continuity/cone-heat.md, lines 45–47. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial
open scoped Topology

variable {p : ℝ[X]} {k : ℕ}

theorem scale_limit (h : X ^ k ∣ p) :
    Tendsto (fun t : ℝ => p.eval t / t ^ k) (𝓝[≠] 0) (𝓝 (p.coeff k)) := by
  obtain ⟨q, rfl⟩ := h
  have he : (X ^ k * q).coeff k = q.eval 0 := by
    simpa only [zero_add, coeff_zero_eq_eval_zero] using coeff_X_pow_mul q k 0
  rw [he]
  refine (q.continuousAt.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [eval_mul, eval_pow, eval_X, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

theorem power_bound_of_dvd (h : X ^ k ∣ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 0, |p.eval t| ≤ C * |t| ^ k := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨|q.eval 0| + 1, add_nonneg (abs_nonneg _) zero_le_one, ?_⟩
  have ht : Tendsto (fun t => |q.eval t|) (𝓝 0) (𝓝 |q.eval 0|) := q.continuousAt.abs
  filter_upwards [ht.eventually_le_const (lt_add_one _)] with t hb
  rw [eval_mul, eval_pow, eval_X, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg _) _)

theorem dvd_of_power_bound
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 0, |p.eval t| ≤ C * |t| ^ k) :
    X ^ k ∣ p := by
  obtain ⟨C, _, hb⟩ := h
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hd : X ^ i ∣ p := X_pow_dvd_iff.mpr fun j hj => ih j hj (hj.trans hi)
    have ht : Tendsto (fun t : ℝ => C * |t| ^ (k-i)) (𝓝[≠] 0) (𝓝 0) := by
      have hn : k - i ≠ 0 := Nat.sub_ne_zero_of_lt hi
      simpa only [id_eq, abs_zero, zero_pow hn, mul_zero] using
        (((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))).abs.pow (k-i)).const_mul C)
    apply abs_nonpos_iff.mp
    refine le_of_tendsto_of_tendsto (scale_limit hd).abs ht ?_
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hbt hn
    have ht0 : t ≠ 0 := hn
    rw [abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr ht0) _), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi.le]
    exact hbt

theorem square_bound (h0 : p.eval 0 = 0) (hp : ∀ t : ℝ, 0 ≤ p.eval t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 0, p.eval t ≤ C * t ^ 2 := by
  have hm : IsLocalMin (fun t => p.eval t) 0 :=
    Eventually.of_forall fun t => h0.trans_le (hp t)
  have h1 := hm.hasDerivAt_eq_zero (p.hasDerivAt 0)
  have hd : X ^ 2 ∣ p := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact (coeff_zero_eq_eval_zero _).trans h0
    · simpa only [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero,
        mul_one] using h1
  obtain ⟨C, hC, hb⟩ := power_bound_of_dvd hd
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with t ht
  rwa [abs_of_nonneg (hp t), sq_abs] at ht

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
