module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair.Definition
import Mathlib.Tactic

/-! Each marked edge affects at most twenty-four side readings.
Weighting the loss before summation lets us keep just the number
of marked edges and an unrestricted sum of squared readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair

open MeasureTheory Finset
open Four.Stream
open Leaf (Side)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C K R τ a : ℝ} {t : E → ℝ}

omit [Fintype V] in
theorem hit_count (hd : Fill.Degree G) (I : Finset E) :
    (∑ i, if Damage.hit G I i then (1:ℝ) else 0) ≤ 24 * I.card := by
  have h : univ.filter (Damage.hit G I) ⊆ Fill.centers (Fill.touched G I) := by
    intro i hi
    rw [Fill.mem_centers]
    rcases (mem_filter.mp hi).2 with hu | he
    · rw [Fill.mem_touched]
      unfold Leaf.corner at hu
      split_ifs at hu
      exacts [.inl hu, .inr hu]
    exact Fill.subset_touched G I he
  have hc := card_le_card h
  rw [Fill.card_centers] at hc
  have hI := Fill.card_touched hd I
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show (univ.filter (Damage.hit G I)).card ≤ 24 * I.card by omega)

theorem young (a x y z : ℝ) :
    a * (x + (y ^ 2 + z ^ 2)) ≤ a ^ 2 * (x ^ 2 + y ^ 4 + z ^ 4) + 1 := by
  nlinarith only [sq_nonneg (2*a*x-1), sq_nonneg (2*a*y^2-1), sq_nonneg (2*a*z^2-1)]

theorem bill_le (hd : Fill.Degree G) (t : E → ℝ) (Δ C a : ℝ) (j : Fin m)
    (z : Reload.Sample N V E m) :
    a * Damage.bill G t z.2.1 C (Polar.time Δ j) (j.val+1) z.1 z.2.2 ≤
    Damage.scale C (Polar.time Δ j) * (a ^ 2 * energy G t Δ j z + 24 * Reload.count z) := by
  have hs := scale_nonneg C (Polar.time Δ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hit_count hd z.2.1)) hs)
  rw [Damage.bill, energy, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : Damage.hit G z.2.1 i
  · rw [ite_eq_left hi, ite_eq_left hi, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (young _ _ _ _) hs
  rw [ite_eq_right hi, ite_eq_right hi, mul_zero, add_zero]
  exact mul_nonneg hs (mul_nonneg (sq_nonneg _) (entry_nonneg _ _ _ _ _ _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair
end
