module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition

/-! The moving singlet weight and the wall history in Ir4 of
`xy-cft/infrared/line.md`. The energy is evaluated at the *current*
physical radius. No common energy on a long chain is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter NonGaussian.Long.Range
open scoped Topology

/-- At step `k` the radius is `2^k * r`. -/
def weight (d : ℝ → ℝ) (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 : ℝ) ^ d (2^k * r) * weight d r k

/-- The weighted pairing with a single fixed inner dipole at radius `r`. -/
def pair (d : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  weight d r k * C r (2^k * r)

/-- The wall reading uses the very same normalization as the pairing. -/
def wall (d : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  weight d r k * m r (2^k * r)

/-- Maximum over every dyadic wall from `r` through `2^k * r`, including
both endpoints. `dyadicWeight` samples its argument only at powers of two. -/
def history (α : ℝ) (d : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  dyadicWeight (fun l => wall d m r (Nat.log 2 l)) α k

variable {α r : ℝ} {d : ℝ → ℝ} {m C : ℝ → ℝ → ℝ} {i k : ℕ}

theorem weight_pos (d : ℝ → ℝ) (r : ℝ) (k : ℕ) : 0 < weight d r k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos (Real.rpow_pos_of_pos two_pos _) ih

theorem weight_le (hd : ∀ s : ℝ, 1 ≤ s → d s ≤ 11/4) (hr : 1 ≤ r) (k : ℕ) :
    weight d r k ≤ ((2 : ℝ)^k) ^ (11/4 : ℝ) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have hs : 1 ≤ (2 : ℝ)^k * r := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) hr
    rw [weight, pow_succ', Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (hd _ hs))
      ih (weight_pos ..).le (by positivity)

theorem le_history (α : ℝ) (d : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (r : ℝ) (hi : i ≤ k) :
    ((2 : ℝ)^i / 2^k)^α * wall d m r i ≤ history α d m r k := by
  simpa only [history, Nat.log_pow (by decide : 1 < 2)] using
    le_dyadicWeight (fun l => wall d m r (Nat.log 2 l)) α hi

theorem wall_le_history (α : ℝ) (d : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (r : ℝ) (k : ℕ) :
    wall d m r k ≤ history α d m r k := by
  simpa only [history, Nat.log_pow (by decide : 1 < 2)] using
    self_le_dyadicWeight (fun l => wall d m r (Nat.log 2 l)) α k

theorem history_le {A : ℝ} (h : ∀ i ≤ k, ((2 : ℝ)^i / 2^k)^α * wall d m r i ≤ A) :
    history α d m r k ≤ A := by
  unfold history dyadicWeight
  erw [Finset.sup'_le_iff]
  intro i hi
  simp only [Nat.log_pow (by decide : 1 < 2)]
  exact h i (Finset.mem_Iic.mp hi)

/-- Every old term loses exactly the same factor. The new wall is the
only other candidate for the maximum. -/
theorem history_succ (α : ℝ) (d : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (r : ℝ) (k : ℕ) :
    history α d m r (k + 1) =
      max ((2 : ℝ)^(-α) * history α d m r k) (wall d m r (k + 1)) := by
  have hterm (i : ℕ) :
      ((2 : ℝ)^i / 2^(k+1))^α * wall d m r i =
        2^(-α) * (((2 : ℝ)^i / 2^k)^α * wall d m r i) := by
    rw [pow_succ, ← div_div, Real.div_rpow (by positivity) (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_comm _ ((2 : ℝ)^α)⁻¹,
      mul_assoc]
  refine le_antisymm (history_le ?_) (max_le ?_ (wall_le_history ..))
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst i
      rw [div_self (by positivity), Real.one_rpow, one_mul]
      exact le_max_right ..
    · rw [hterm]
      exact le_max_of_le_left
        (mul_le_mul_of_nonneg_left (le_history α d m r (Nat.le_of_lt_succ h)) (by positivity))
  · rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 2^(-α))]
    apply history_le
    intro i hi
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2^(-α)), mul_comm, ← hterm]
    exact le_history α d m r (hi.trans (Nat.le_succ k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
