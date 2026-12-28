module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from the antisymmetric estimate on two independent rings
to the fourth-moment error needed in one word. Dilation is removed
once after multiplication by the joint density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Finset PowerSeries

variable {Ω : Type*} {s : Finset Ω} {q : Ω → ℝ}
    {k : ℕ} {r A B L M : ℝ} {F G D ρ : Ω → Direction}

theorem eighth (hq : ∀ x ∈ s, 0 ≤ q x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : ∑ x ∈ s, q x * testNorm k r (F x)^8 ≤ L^8)
    (hg : ∑ x ∈ s, q x * testNorm k r (G x)^8 ≤ M^8)
    (hd : ∀ x ∈ s, testNorm k r (D x) ≤ A * testNorm k r (F x) + B * testNorm k r (G x)) :
    ∑ x ∈ s, q x * testNorm k r (D x)^8 ≤ (2 * (A*L+B*M))^8 := by
  calc
    _ ≤ ∑ x ∈ s, (2:ℝ)^7 * (A^8 * (q x * testNorm k r (F x)^8) +
        B^8 * (q x * testNorm k r (G x)^8)) := by
      refine sum_le_sum fun x hx => ?_
      have ht := (pow_le_pow_left₀ (apply_nonneg _ _) (hd x hx) 8).trans
        (add_pow_le (mul_nonneg hA (apply_nonneg _ _)) (mul_nonneg hB (apply_nonneg _ _)) _)
      refine (mul_le_mul_of_nonneg_left ht (hq x hx)).trans_eq ?_
      rw [mul_pow A, mul_pow B, mul_left_comm (q x), mul_add, mul_left_comm (q x) (A^8),
        mul_left_comm (q x) (B^8)]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, mul_pow]
      have hc := add_le_add (mul_le_mul_of_nonneg_left hf (pow_nonneg hA 8))
        (mul_le_mul_of_nonneg_left hg (pow_nonneg hB 8))
      rw [← mul_pow, ← mul_pow] at hc
      exact mul_le_mul (by norm_num) (hc.trans
        (pow_add_pow_le (mul_nonneg hA hL) (mul_nonneg hB hM) (by decide)))
        (add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun x hx =>
          mul_nonneg (hq x hx) (by positivity))) (mul_nonneg (by positivity) (sum_nonneg fun x hx =>
          mul_nonneg (hq x hx) (by positivity)))) (by norm_num)

theorem recover_radius (hr : 0 < r) (hu : r ≤ 1) (k : ℕ) (f : Direction) :
    testNorm k 1 f ≤ (r⁻¹)^k * testNorm k r f := by
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hr _), testNorm, radius_eq, radius_eq,
    abs_one, abs_of_pos hr, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hu (mem_range_succ_iff.mp hi)) (apply_nonneg _ _)

theorem density_fourth (hq : ∀ x ∈ s, 0 ≤ q x) (hr : 0 < r) (hu : r ≤ 1)
    (hρ : ∑ x ∈ s, q x * testNorm k r (ρ x)^8 ≤ L^8)
    (hd : ∑ x ∈ s, q x * testNorm k r (D x)^8 ≤ M^8) :
    ∑ x ∈ s, q x * testNorm k 1 (ρ x * D x)^4 ≤ ((r⁻¹)^k * (L*M))^4 := by
  have h₁ := cauchy (X := fun x => testNorm k r (ρ x)^4)
    (Y := fun x => testNorm k r (D x)^4) (by positivity : 0 ≤ L^4) (by positivity : 0 ≤ M^4) hq
    (by simpa only [← pow_mul] using hρ) (by simpa only [← pow_mul] using hd)
  rw [mul_pow, mul_pow L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm (((r⁻¹)^k)^4), ← mul_pow, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _)
    ((recover_radius hr hu _ _).trans
      (mul_le_mul_of_nonneg_left (map_mul_le_mul _ _ _) (by positivity))) _) (hq x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
