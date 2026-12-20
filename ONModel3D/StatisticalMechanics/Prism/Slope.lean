module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Discrete convexity for free-prism log partition functions,
ising-ii/center.md, lines 101–132, and prism/layer.md, lines 10–29. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Finset

def slope (P : ℕ → ℝ) (n : ℕ) : ℝ := P (n + 1) - P n

variable {P : ℕ → ℝ} {n r L : ℕ}

theorem sum_slope (P : ℕ → ℝ) (n r : ℕ) :
    ∑ j ∈ range r, slope P (n + j) = P (n + r) - P n := by
  simpa only [slope, Nat.add_assoc, Nat.add_zero] using
    sum_range_sub (fun i => P (n + i)) r

theorem secant_bounds (hP : Monotone (slope P)) (n r : ℕ) :
    (r : ℝ) * slope P n ≤ P (n + r) - P n ∧
      P (n + r) - P n ≤ (r : ℝ) * slope P (n + r) := by
  rw [← sum_slope]
  constructor
  · simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range r) fun j _ => hP (Nat.le_add_right n j))
  · simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range r) fun j hj => hP (Nat.add_le_add_left (mem_range.mp hj).le n))

theorem second_difference_bound (hP : Monotone (slope P)) (hr : r ≤ n) :
    0 ≤ P (n + r) + P (n - r) - 2 * P n ∧
    P (n + r) + P (n - r) - 2 * P n ≤
      (r : ℝ) * (slope P (n + r) - slope P (n - r)) := by
  have hm := secant_bounds hP (n - r) r
  rw [Nat.sub_add_cancel hr] at hm
  have hp := secant_bounds hP n r
  constructor
  · linarith only [hp.1, hm.2]
  · linarith only [hp.2, hm.1]

theorem secant_lower (hP : Monotone (slope P)) {k : ℕ} (hk : k ≤ n) (b : ℝ) :
    (k : ℝ) * (b - slope P n) ≤
      (P (n - k) - b * ((n - k : ℕ) : ℝ)) - (P n - b * (n : ℝ)) := by
  have h := (secant_bounds hP (n - k) k).2
  rw [Nat.sub_add_cancel hk] at h
  rw [Nat.cast_sub hk]
  linarith only [h]

/-- Fixing an offset in the telescoping sum gives an injective family
of indices inside the full interval of first differences. -/
theorem sum_slope_gap_le (hP : Monotone (slope P)) (hr : r ≤ 2 * L) (w : ℕ) :
    ∑ l ∈ Icc L (L + w), (slope P (2 * l + r) - slope P (2 * l - r)) ≤
      2 * (r : ℝ) * (slope P (2 * (L + w) + r) - slope P (2 * L - r)) := by
  have hsum (l : ℕ) (hl : l ∈ Icc L (L + w)) :
      slope P (2 * l + r) - slope P (2 * l - r) =
        ∑ j ∈ range (2 * r), slope (slope P) (2 * l - r + j) := by
    have := mem_Icc.mp hl
    rw [sum_slope, show 2 * l - r + 2 * r = 2 * l + r by omega]
  rw [sum_congr rfl hsum, sum_comm]
  let S := Ico (2 * L - r) (2 * (L + w) + r)
  have htel : ∑ i ∈ S, slope (slope P) i =
      slope P (2 * (L + w) + r) - slope P (2 * L - r) :=
    sum_Ico_sub (slope P) (by omega)
  rw [← htel]
  calc
    _ ≤ ∑ _j ∈ range (2 * r), ∑ i ∈ S, slope (slope P) i := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      refine sum_le_sum_of_injOn (fun l : ℕ => 2 * l - r + j) ?_ ?_ (fun _ _ => le_rfl)
        (fun i _ _ => sub_nonneg.mpr (hP (Nat.le_succ i)))
      · intro l hl t ht he
        have := mem_Icc.mp hl
        have := mem_Icc.mp ht
        dsimp only at he
        omega
      · intro i hi
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
        have := mem_Icc.mp hl
        exact mem_Ico.mpr (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
end
