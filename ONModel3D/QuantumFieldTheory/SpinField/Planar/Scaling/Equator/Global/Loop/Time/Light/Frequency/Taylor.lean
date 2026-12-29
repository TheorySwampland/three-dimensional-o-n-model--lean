module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Taylor.Error
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-! # Bounds on the coefficients in the ordinary monomial basis -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Polynomial

private theorem binomial_norm (k j : ℕ) :
    ‖((X - 1 : Polynomial ℂ)^k).coeff j‖ = (k.choose j : ℝ) := by
  rw [show (X - 1 : Polynomial ℂ) = X + C (-1 : ℂ) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]

private theorem sum_choose {N k : ℕ} (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N + 1), (k.choose j : ℝ)) = 2^k := by
  have hs : Finset.range (k + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (Nat.succ_le_succ hk)
  rw [← Finset.sum_subset hs (by
    intro j _ hj
    have hkj : k < j := Nat.lt_of_succ_le (Nat.le_of_not_gt fun h => hj (Finset.mem_range.mpr h))
    rw [Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero])]
  exact_mod_cast Nat.sum_range_choose k

theorem series_coeff {f : ℂ → ℂ} {B : ℝ} (hd : DiffContOnCl ℂ f (Metric.ball 1 (3/2)))
    (hb : ∀ z ∈ Metric.sphere (1 : ℂ) (3/2), ‖f z‖ ≤ B) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ‖(series f N).coeff j‖ ≤ B * 4^(N + 1) := by
  let c (k : ℕ) := (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 1
  have h0 := series_centered_coeff_bound hd hb 0
  rw [pow_zero, div_one] at h0
  have hB : 0 ≤ B := (norm_nonneg _).trans h0
  have hc (k : ℕ) : ‖c k‖ ≤ B :=
    (series_centered_coeff_bound hd hb k).trans (div_le_self hB (one_le_pow₀ (by norm_num)))
  calc
    _ ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ‖c k‖ * (k.choose j : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change ‖(∑ k ∈ Finset.range (N + 1), C (c k) * (X - 1)^k : Polynomial ℂ).coeff j‖ ≤ _
      rw [← lcoeff_apply, map_sum]
      simp only [lcoeff_apply, coeff_C_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, binomial_norm]
    _ = ∑ k ∈ Finset.range (N + 1), ‖c k‖ * (2 : ℝ)^k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.mul_sum, sum_choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ ≤ ∑ k ∈ Finset.range (N + 1), B * (2 : ℝ)^k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc k) (pow_nonneg zero_le_two _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1),
        show (2 : ℝ) - 1 = 1 by norm_num, div_one]
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
