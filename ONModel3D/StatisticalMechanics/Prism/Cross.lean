module

public import ONModel3D.StatisticalMechanics.Prism.Slope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! Finite end cross ratios and slope differences, ising-ii/center.md,
lines 20–27 and 126–132, and prism/sampling.md, lines 12–16. A single
finite extension bounds every slope gap in a prescribed window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Finset

def cross (P : ℕ → ℝ) (n m : ℕ) : ℝ := P n + P (n + 2 * m) - 2 * P (n + m)

variable {P : ℕ → ℝ} {n k m L r : ℕ}

theorem cross_eq_sum (P : ℕ → ℝ) (n m : ℕ) :
    cross P n m = ∑ j ∈ range m, (slope P (n + m + j) - slope P (n + j)) := by
  rw [sum_sub_distrib, sum_slope, sum_slope, cross, two_mul m, ← Nat.add_assoc]
  linarith

theorem cross_nonneg (hP : Monotone (slope P)) (n m : ℕ) : 0 ≤ cross P n m := by
  rw [cross_eq_sum]
  exact sum_nonneg fun j _ => sub_nonneg.mpr (hP (by omega))

private theorem prefix_le_cross (hP : Monotone (slope P)) (n : ℕ) (hkm : k ≤ m) :
    ∑ j ∈ range k, (slope P (n + m + j) - slope P (n + j)) ≤ cross P n m := by
  rw [cross_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hkm) fun j _ _ =>
    sub_nonneg.mpr (hP (by omega))

theorem cross_mono (hP : Monotone (slope P)) (n : ℕ) : Monotone (cross P n) := by
  intro a b hab
  refine le_trans ?_ (prefix_le_cross hP n hab)
  rw [cross_eq_sum]
  exact sum_le_sum fun j _ => sub_le_sub (hP (by omega)) le_rfl

theorem slope_gap_le_cross (hP : Monotone (slope P)) (_hk : 0 < k) (hkm : k ≤ m) :
    (k : ℝ) * (slope P (n + m) - slope P (n + k)) ≤ cross P n m := by
  refine le_trans ?_ (prefix_le_cross hP n hkm)
  calc
    _ = ∑ _j ∈ range k, (slope P (n + m) - slope P (n + k)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun j hj =>
      sub_le_sub (hP (Nat.le_add_right (n + m) j)) (hP (Nat.add_le_add_left (mem_range.mp hj).le n))

theorem sum_slope_gap_le_cross (hP : Monotone (slope P)) (hr : r < L) (w : ℕ) :
    ∑ l ∈ Icc L (L + w), (slope P (2 * l + r) - slope P (2 * l - r)) ≤
      2 * (r : ℝ) * cross P L (L + 2 * w + r) / ((L : ℝ) - r) := by
  have hk : 0 < L - r := Nat.sub_pos_of_lt hr
  have h := slope_gap_le_cross (n := L) (m := L + 2 * w + r) hP hk (by omega)
  rw [Nat.cast_sub hr.le, show L + (L + 2 * w + r) = 2 * (L + w) + r by omega,
    show L + (L - r) = 2 * L - r by omega] at h
  have hp : 0 < (L : ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hr)
  refine (sum_slope_gap_le hP (show r ≤ 2 * L by omega) w).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hp).mpr h)
    (mul_nonneg zero_le_two (Nat.cast_nonneg _))

theorem sum_slope_gap_le_of_cross (hP : Monotone (slope P)) (hr : r < L)
    {q : ℝ} (hq : ∀ m, cross P L m ≤ q) (w : ℕ) :
    ∑ l ∈ Icc L (L + w), (slope P (2 * l + r) - slope P (2 * l - r)) ≤
      2 * (r : ℝ) * q / ((L : ℝ) - r) :=
  (sum_slope_gap_le_cross hP hr w).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hq _) (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
    (sub_nonneg.mpr (Nat.cast_le.mpr hr.le)))

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
end
