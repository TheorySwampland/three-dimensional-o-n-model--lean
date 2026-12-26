module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Swap

/-! The coefficient at a fixed merged table, after factoring out its
edge intensities. Multiplication by the multiplicity of the chosen bond
gives the same square on both sides of the strand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

open scoped Classical

def factor (u v : E → V) (t : E → ℝ) (n : E → ℕ) (e : E) :=
  ∑ j, coefficient u v t n e j ^ 2

omit [Fintype V] [DecidableEq V] in
theorem factor_nonneg (u v : E → V) (t : E → ℝ) (n : E → ℕ) (e : E) :
    0 ≤ factor u v t n e := sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] [DecidableEq V] in
theorem factor_zero (u v : E → V) (t : E → ℝ) {e : E} (he : n e = 0) :
    factor u v t n e = 0 := by
  exact sum_eq_zero fun j _ => (Nat.not_lt_zero _ (j.isLt.trans_eq he)).elim

omit [Fintype V] [DecidableEq V] in
theorem Link.current_sq (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (t : E → ℝ) (n : E → ℕ) :
    current u v t n k ^ 2 = current u v t n c ^ 2 := by
  rcases h.same_or_neg hoff with hs | hs
  · refine congrArg (· ^ 2) (sum_congr rfl fun x _ => ?_)
    by_cases hx : charge u v (flux x) = 1
    · rw [hs _ hx]
    simp [half, Merge.tilt, hx]
  · have he : current u v t n k = -current u v t n c := by
      rw [current, current, ← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : charge u v (flux x) = 1
      · rw [hs _ hx, Int.cast_neg, mul_neg]
      simp [half, Merge.tilt, hx]
    rw [he, neg_sq]

omit [Fintype V] [DecidableEq V] in
theorem Link.factor_mul (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (t : E → ℝ) (n : E → ℕ) :
    (n k : ℝ) * factor u v t n k = (n c : ℝ) * factor u v t n c := by
  rw [factor, factor, sum_coefficient_sq, sum_coefficient_sq, h.current_sq hoff]

omit [Fintype V] [DecidableEq V] in
theorem Link.factor_swap (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (t : E → ℝ) (n : E → ℕ) :
    factor u v t (swap k c n) k = factor u v t n c ∧
    factor u v t (swap k c n) c = factor u v t n k := by
  constructor
  · by_cases hn : n c = 0
    · rw [factor_zero _ _ _ ((swap_k _ _ _).trans hn), factor_zero _ _ _ hn]
    refine mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hn) ?_
    conv_lhs => lhs; rw [← swap_k k c n]
    rw [factor, factor, sum_coefficient_sq, sum_coefficient_sq, h.current_swap hoff,
      h.current_sq hoff]
  · by_cases hn : n k = 0
    · rw [factor_zero _ _ _ ((swap_c _ _ _).trans hn), factor_zero _ _ _ hn]
    refine mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hn) ?_
    conv_lhs => lhs; rw [← swap_c k c n]
    rw [factor, factor, sum_coefficient_sq, sum_coefficient_sq, h.current_swap hoff,
      h.current_sq hoff]

omit [Fintype V] [DecidableEq V] in
theorem Link.factor_le (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (t : E → ℝ) (hn : n k ≤ n c) :
    factor u v t n c ≤ factor u v t n k := by
  by_cases hz : n c = 0
  · rw [factor_zero _ _ _ hz]
    exact factor_nonneg _ _ _ _ _
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hz)),
    ← h.factor_mul hoff]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (factor_nonneg u v t n k)

omit [DecidableEq V] in
theorem part_eq_factor (u v : E → V) (J t : E → ℝ) (n : E → ℕ) (e : E) :
    part u v J t n e = Merge.intensity J n * factor u v t n e /
      (Z u v J t 1 * Z u v J 0 1) := by rw [part, Merge.mergedDiff_eq]; rfl

omit [DecidableEq V] in
theorem Link.part_mul (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (J t : E → ℝ) (n : E → ℕ) :
    (n k : ℝ) * part u v J t n k = (n c : ℝ) * part u v J t n c := by
  rw [Strand.part_mul, Strand.part_mul, h.current_sq hoff]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
