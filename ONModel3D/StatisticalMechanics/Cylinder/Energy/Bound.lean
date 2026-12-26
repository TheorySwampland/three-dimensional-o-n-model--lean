module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The absence of a zero mode bounds the number of slots and every
momentum component by the oscillator frequency in units of 2π. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

theorem charge_le (a : Occupation) : 2 * π * (charge a : ℝ) ≤ frequency a := by
  rw [frequency_eq, charge_eq, Finsupp.sum, Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => le_mul_of_one_le_left (Nat.cast_nonneg _) (length_ge k))
    (by positivity)

theorem frequency_nonneg (a : Occupation) : 0 ≤ frequency a :=
  le_trans (by positivity) (charge_le a)

theorem frequency_eq_zero (a : Occupation) : frequency a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hc := charge_le a
    rw [h] at hc
    exact (charge_eq_zero a).mp (Nat.cast_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hc (by positivity)) (Nat.cast_nonneg _)))
  rintro rfl
  exact frequency_zero

theorem gap {a : Occupation} (ha : a ≠ 0) : 2 * π ≤ frequency a := by
  refine le_trans ?_ (charge_le a)
  exact le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (charge_eq_zero a).mp ha))

theorem mode_le {a : Occupation} {k : Mode} (hk : k ∈ a.support) :
    2 * π * length k ≤ frequency a := by
  rw [frequency_weight]
  exact mul_le_mul_of_nonneg_left
    (Finsupp.le_weight_of_ne_zero length_nonneg (Finsupp.mem_support_iff.mp hk)) (by positivity)

theorem momentum_le (a : Occupation) (i : Fin 2) :
    2 * π * |(totalMomentum a i : ℝ)| ≤ frequency a := by
  rw [frequency_eq, totalMomentum, Finsupp.sum,
    Finset.sum_apply (M := fun _ : Fin 2 => ℤ) i a.support (fun k => a k • k.val), Int.cast_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine sum_le_sum fun k _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_coord_le k i) (Nat.cast_nonneg _)

theorem admissible {L : ℕ+} {a : Occupation} (h : frequency a < π * L.val) :
    Admissible L (some (totalMomentum a)) := by
  intro k hk i
  obtain rfl := Option.some.inj hk
  have hx : 2 * |(totalMomentum a i : ℝ)| < L.val := by
    apply lt_of_mul_lt_mul_left _ pi_pos.le
    rw [← mul_assoc, mul_comm π]
    exact (momentum_le a i).trans_lt h
  have hi : 2 * |totalMomentum a i| < (L.val:ℤ) := by exact_mod_cast hx
  constructor <;> linarith only [hi, le_abs_self (totalMomentum a i),
    neg_le_abs (totalMomentum a i)]

theorem outside {L : ℕ+} {a : Occupation} (h : ¬Admissible L (some (totalMomentum a))) :
    π * L.val ≤ frequency a := le_of_not_gt fun hf => h (admissible hf)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
