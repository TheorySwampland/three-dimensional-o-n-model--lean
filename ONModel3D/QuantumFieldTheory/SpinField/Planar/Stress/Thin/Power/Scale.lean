module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed gain at one integer scale yields a strict power at all
larger scales. The final inner shell lies strictly below the outer one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power

private theorem bracket {b s R : ℕ} (hb : 2 ≤ b) (hs : 1 ≤ s) (hR : b * s ≤ R) :
    ∃ n : ℕ, b^n * s < R ∧ R ≤ b^(n+1) * s := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (show 1 < b from hb)
  have he : ∃ j : ℕ, R ≤ b^j * s := ⟨k, hk.le.trans (Nat.le_mul_of_pos_right _ hs)⟩
  have hj := Nat.find_spec he
  cases hn : Nat.find he with
  | zero =>
    rw [hn, pow_zero, one_mul] at hj
    have h := (Nat.mul_le_mul_right s hb).trans hR
    omega
  | succ n =>
    refine ⟨n, lt_of_not_ge (Nat.find_min he (by omega : n < Nat.find he)), ?_⟩
    rwa [hn] at hj

theorem exists_exponent {b : ℕ} (hb : 2 ≤ b) :
    ∃ σ : ℝ, 1 / 2 < σ ∧ ∀ s R : ℕ, 1 ≤ s → b * s ≤ R →
      ∃ n : ℕ, b ^ n * s < R ∧
        ((1 : ℝ) / 2 * Real.sqrt (1 / (b : ℝ))) ^ n ≤ (2 * b : ℝ) * ((s : ℝ) / R) ^ σ := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hp : 0 < (b : ℝ) := zero_lt_one.trans hb'
  let σ := (1 : ℝ) / 2 + Real.logb b 2
  have hσ : 1 / 2 < σ := lt_add_of_pos_right _ (Real.logb_pos hb' one_lt_two)
  have hpow : (b : ℝ) ^ σ = 2 * Real.sqrt b := by
    rw [show σ = _ from rfl, Real.rpow_add hp, Real.rpow_logb hp hb'.ne' zero_lt_two,
      Real.sqrt_eq_rpow, mul_comm]
  have hr : (1 : ℝ) / 2 * Real.sqrt (1 / (b : ℝ)) = ((b : ℝ)⁻¹) ^ σ := by
    rw [Real.inv_rpow hp.le, hpow, mul_inv, one_div, one_div, Real.sqrt_inv]
  refine ⟨σ, hσ, ?_⟩
  intro s R hs hR
  obtain ⟨n, hn, hu⟩ := bracket hb hs hR
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨n, hn, ?_⟩
  have hc : ((b : ℝ)⁻¹)^n ≤ (b : ℝ) * ((s : ℝ) / R) := by
    rw [inv_pow, ← one_div, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity : 0 < (b : ℝ)^n) hR', one_mul]
    rw [pow_succ] at hu
    rw [mul_comm ((b : ℝ) * s), ← mul_assoc]
    exact_mod_cast hu
  rw [hr, Real.rpow_pow_comm (by positivity)]
  have ht := Real.rpow_le_rpow (by positivity) hc (by linarith : 0 ≤ σ)
  rw [Real.mul_rpow hp.le (by positivity), hpow] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩) zero_le_two) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
