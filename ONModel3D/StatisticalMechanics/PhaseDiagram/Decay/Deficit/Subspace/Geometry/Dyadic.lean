module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Subspace
public import Mathlib.Data.Nat.Log

/-! Dyadic lengths and rounding at the last order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter Terminal

variable {x y A : ℝ} {n m R r : ℕ}

/-- Logarithm of the lower dyadic approximation, clipped at length one. -/
def dyadicLog (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊

def dyadic (x : ℝ) : ℕ := 2 ^ dyadicLog x

theorem one_dyadic (x : ℝ) : 1 ≤ dyadic x :=
  Nat.one_le_pow _ _ (by decide)

theorem dyadic_cast (x : ℝ) : (dyadic x:ℝ) = 2^dyadicLog x := by
  simp [dyadic]

theorem dyadic_le (hx : 1 ≤ x) : (dyadic x:ℝ) ≤ x := by
  have hh : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff _).mpr hx
  exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0))).trans
    (Nat.floor_le (zero_le_one.trans hx))

theorem dyadic_max (x : ℝ) : (dyadic x:ℝ) ≤ max 1 x := by
  rcases le_or_gt 1 x with hx | hx
  · exact (dyadic_le hx).trans (le_max_right _ _)
  · have h : ⌊x⌋₊ < 1 := lt_of_not_ge fun h => hx.not_ge ((Nat.one_le_floor_iff _).mp h)
    simp [dyadic, dyadicLog, show ⌊x⌋₊ = 0 by omega, hx.le]

theorem dyadic_gt (x : ℝ) : x < 2 * (dyadic x:ℝ) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
  rw [pow_succ'] at h
  exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast h)

theorem dyadic_mono (h : x ≤ y) : dyadic x ≤ dyadic y :=
  Nat.pow_le_pow_right (by decide) (Nat.log_mono_right (Nat.floor_mono h))

theorem dyadicLog_le {n : ℕ} (h : x ≤ (2:ℝ)^n) : dyadicLog x ≤ n := by
  have h' := Nat.log_mono_right (b := 2) (Nat.floor_mono h)
  rw [show ⌊(2:ℝ)^n⌋₊ = (2:ℕ)^n by exact_mod_cast Nat.floor_natCast ((2:ℕ)^n),
    Nat.log_pow (by decide)] at h'
  exact h'

theorem pow_two_divides (h : (2:ℕ)^m ≤ 2^n) : 2^m ∣ 2^n :=
  pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)

/-- The elementary comparison needed after rounding the last order upwards. -/
theorem last_order_le (hA : 0 ≤ A) (hR : 1 ≤ R) :
    (lastOrder A R:ℝ) ≤ 2 * (R:ℝ)^(1/(A+1)) := by
  have h₁ : 1 ≤ (R:ℝ)^(1/(A+1)) := Real.one_le_rpow (cast_one hR) (by positivity)
  unfold lastOrder
  linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (R:ℝ)^(1/(A+1)))]

/-- A polynomial lower bound for the radius uniform up to the last order. -/
theorem radius_ge (hA : 0 ≤ A) :
    ∀ᶠ r : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → r ≤ lastOrder A R → (r:ℝ)^A ≤ R := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2:ℝ)^(A+1)))] with r hr hh R hR h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  have h₁ := Real.rpow_le_rpow (Nat.cast_nonneg r) (h'.trans (last_order_le hA hR))
    (by linarith : 0 ≤ A+1)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg R),
    one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one,
    Real.rpow_add_one (Nat.cast_pos.mpr hr).ne'] at h₁
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
  rw [mul_comm _ ((r:ℝ)^A)]
  exact h₁.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
