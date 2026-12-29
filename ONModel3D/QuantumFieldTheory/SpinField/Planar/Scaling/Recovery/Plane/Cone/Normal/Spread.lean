module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! A one-step difference for a contraction controls every integer
displacement and, with the same commuting smoothing, higher differences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V P : E →L[ℂ] E}

private theorem operator_pow_le (B : E →L[ℂ] E) (n : ℕ) : ‖B^n‖ ≤ ‖B‖^n := by
  cases n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n => exact norm_pow_le' B (Nat.succ_pos n)

private theorem contraction_pow {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1) (n : ℕ) : ‖B^n‖ ≤ 1 :=
  (operator_pow_le B n).trans (pow_le_one₀ (norm_nonneg _) hB)

theorem spread (hv : ‖V‖ ≤ 1) (k : ℕ) : ‖(1 - V^k) * P‖ ≤ (k:ℝ) * ‖(1 - V) * P‖ := by
  rw [← geom_sum_mul_neg V k, mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range k, ‖(1 - V) * P‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (contraction_pow hv i))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem spread_power (hv : ‖V‖ ≤ 1) (hp : ‖P‖ ≤ 1) (hc : Commute V P)
    (k n m t : ℕ) (hr : n*m ≤ t) : ‖(1 - V^k)^m * P^t‖ ≤ ((k:ℝ) * ‖(1 - V)*P^n‖)^m := by
  let T := (1 - V^k) * P^n
  have hd : Commute (1 - V^k) (P^n) := (Commute.one_left _).sub_left (hc.pow_pow k n)
  have he : (1 - V^k)^m * P^t = T^m * P^(t-n*m) := by
    dsimp only [T]
    rw [hd.mul_pow, mul_assoc, ← pow_mul, ← pow_add, Nat.add_sub_of_le hr]
  rw [he]
  calc
    _ ≤ ‖T^m‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (contraction_pow hp _))
    _ ≤ ‖T‖^m := operator_pow_le T m
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (spread hv k) m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
