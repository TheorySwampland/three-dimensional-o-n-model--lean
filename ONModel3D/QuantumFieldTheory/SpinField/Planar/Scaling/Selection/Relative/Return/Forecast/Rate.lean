module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common choice of the two screening tolerances. The threshold
for the box size is independent of the aspect ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

variable {C D E X W : ℝ} {k : ℕ}

theorem accuracy (hC : 1 ≤ C) (hX : 0 < X) (B : ℕ) (k : ℕ) :
    2 * (C*((B:ℝ)+1)^6/X^(k*2)) < (2*C*((B:ℝ)+1)^6/X^k)^2 := by
  have hY : 1 ≤ C*((B:ℝ)+1)^6 :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  rw [pow_mul,div_pow,← mul_div_assoc,mul_assoc 2 C]
  exact div_lt_div_of_pos_right (by nlinarith only [hY]) (by positivity)

theorem combine (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hX : 0 < X)
    (hW : 0 ≤ W) (B k : ℕ) :
    3*(2*C*((B:ℝ)+1)^6/X^k) + E*((↑(2*B:ℕ):ℝ)^6)*(D*X)^4*W ≤
      (6*C+64*E*D^4)*((B:ℝ)+1)^6*(1/X^k+X^4*W) := by
  have hB : (B:ℝ)^6 ≤ ((B:ℝ)+1)^6 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  push_cast
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 64*E*D^4))
        (by positivity)) (by positivity))
    exact le_of_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ 6*C)) hB
        (by positivity) (by positivity)) (by positivity))
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
