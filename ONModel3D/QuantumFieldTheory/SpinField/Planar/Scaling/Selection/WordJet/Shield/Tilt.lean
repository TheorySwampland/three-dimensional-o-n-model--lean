module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Potential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Individual fixed moments of an exponential weight from moments
of its potential, including the remote part of the experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries

variable {Ω : Type} {s : Finset Ω} {q : Ω → ℝ} {k p : ℕ} {K : ℝ}
    {f : Direction} {P : Ω → Direction}

theorem coeff_exp_bound (n : ℕ) : |coeff n (PowerSeries.exp ℝ)| ≤ 1 := by
  rw [coeff_exp, map_div₀, map_one, map_natCast]
  have h : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [abs_of_nonneg (by positivity)]
  exact (one_div_le_one_div_of_le zero_lt_one h).trans_eq (div_self one_ne_zero)

theorem tilt_cost (hf : constantCoeff f = 0) (k : ℕ) :
    testNorm k 1 (tilt f) ≤ (k+1:ℝ) * (1 + testNorm k 1 f)^k := by
  let P i := C (coeff i (PowerSeries.exp ℝ)) * f ^ i
  have he : testNorm k 1 (tilt f) = testNorm k 1 (∑ i ∈ range (k+1), P i) := by
    rw [testNorm, radius_eq, radius_eq]
    exact sum_congr rfl fun j hj => by rw [tilt_coeff hf (mem_range_succ_iff.mp hj)]
  rw [he]
  have h₀ := apply_nonneg (testNorm k 1) f
  have hb (i : ℕ) (hi : i ∈ range (k+1)) :
      testNorm k 1 (P i) ≤ (1 + testNorm k 1 f)^k := by
    unfold P
    rw [test_scale]
    refine (mul_le_of_le_one_left (apply_nonneg _ _) (coeff_exp_bound i)).trans ?_
    have hp : testNorm k 1 (f ^ i) ≤ (1 + testNorm k 1 f)^i := by
      simpa only [prod_const, card_range] using prod_le (test_one k 1).le (range i)
        (fun _ => f) (B := fun _ => 1 + testNorm k 1 f)
        (fun _ _ => le_add_of_nonneg_left zero_le_one)
    exact hp.trans (pow_le_pow_right₀ (le_add_of_nonneg_right h₀) (mem_range_succ_iff.mp hi))
  refine (map_sum_le_sum _ _ _).trans ((sum_le_sum hb).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem tilt_moment (hq : ∀ x ∈ s, 0 ≤ q x) (hf : ∀ x ∈ s, constantCoeff (P x) = 0)
    (hm : ∑ x ∈ s, q x * (1 + testNorm k 1 (P x))^(k*p) ≤ K) :
    ∑ x ∈ s, q x * testNorm k 1 (tilt (P x))^p ≤ (k+1:ℝ)^p * K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg _ _) (tilt_cost (hf x hx) k) _) (hq x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
