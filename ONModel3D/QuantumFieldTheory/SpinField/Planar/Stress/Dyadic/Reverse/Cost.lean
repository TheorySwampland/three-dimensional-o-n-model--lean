module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Parameter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of the chosen strips and number of steps

The edge coefficient is a contraction because the exponent of the
number of steps cancels the power of the gap. The main faces leave a
Gaussian bound in the fourth-root variable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

variable {β c C D κ x H : ℝ} {N r g m : ℕ}

private theorem power_cancel (hβ : 0 < β) (hx : 0 < x) :
    x ^ power β * (x ^ power β) ^ β = x ^ β := by
  rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  have he : power β + power β * β = β := by
    unfold power
    field_simp
  rw [he]

theorem edge_contract (hβ : 0 < β) (hC : 0 < C) (hD : 1 ≤ D)
    (hκ : 0 < κ) (hx : 0 < x)
    (hcost : C * 16 * (32 * D) ^ β * κ ^ (1 + β) ≤ 1 / 2)
    (hN : (N : ℝ) ≤ κ * x ^ power β)
    (hr : (r : ℝ) / g ≤ 16 * N) (hm : (m : ℝ) / g ≤ 32 * D * N / x) :
    edgeCost β C r g m ≤ 1 / 2 := by
  have hD' := zero_lt_one.trans_le hD
  have h₁ := hr.trans (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 16))
  have h₂ := hm.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 32 * D)) hx.le)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC.le)
    (Real.rpow_le_rpow (by positivity) h₂ hβ.le) (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) hcost
  rw [Real.div_rpow (by positivity) hx.le, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hκ.le (by positivity), Real.rpow_add hκ 1 β, Real.rpow_one]
  have hp := Real.rpow_pos_of_pos hx β
  field_simp
  exact power_cancel hβ hx

theorem face_contract (hc : 0 < c) (hC : 0 < C) (hD : 1 ≤ D)
    (hgain : C + 1 ≤ c * D ^ 2)
    (he : min (r : ℝ) H = x ^ 4)
    (hr : 0 < r) (hm : 0 < m) (hwidth : D * (r : ℝ) ≤ m * x) :
    faceCost c C r m H ≤ C * exp (-(x ^ 2)) := by
  have hD' := zero_lt_one.trans_le hD
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h₁ : (r : ℝ) / m ≤ x := by
    rw [div_le_iff₀ hm', mul_comm]
    exact (le_mul_of_one_le_left hr'.le hD).trans hwidth
  have h₂ : D ≤ (m : ℝ) / r * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr']
    exact hwidth
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) hC.le
  have h₄ := mul_le_mul_of_nonneg_right
    (hgain.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD'.le h₂ 2) hc.le))
    (sq_nonneg x)
  unfold faceCost
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h₃, h₄])) hC.le

theorem tail_contract {a : ℝ} (hN : κ / 2 * x ^ a ≤ N) :
    (1 / 2 : ℝ) ^ N ≤ exp (-((κ / 2 * log 2) * x ^ a)) := by
  have he : exp ((N : ℝ) * log 2) = (2 : ℝ) ^ N := by
    rw [Real.exp_natCast_mul, Real.exp_log zero_lt_two]
  rw [one_div, inv_pow, ← he,
    ← Real.exp_neg, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hN (Real.log_nonneg one_le_two)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
