module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Truncate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The finite prediction, the high-moment clipping error and the bounded mean all fit the same rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Real (exp log)

variable {b d D C L : ℝ} {j m k : ℕ}

theorem clipping_scale (hb : 1 ≤ b) (j : ℕ) :
    (C*(b^3)^j)^2 / level b j ≤ C^2*rate b 12 j := by
  rw [mul_pow,pow_right_comm (b^3),← pow_mul b 3 2,level,div_eq_mul_inv,← inv_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (gain_rate hb (m := 3*2) (n := 12) (l := 20)
    (by decide) j) (sq_nonneg _)

theorem truncation_scale (hb : 1 ≤ b) (hd : 0 < d) (hD : 0 ≤ D)
    (h : 15 * log b ≤ d*D) (hC : 0 ≤ C) (hL : 0 ≤ L) (hm : 32 ≤ m) (j : ℕ) :
    truncation (C*(b^3)^j) d (level b j) (L*rate b m j) (radius D j) ≤
      (C*(1-exp (-d))⁻¹ + 2*C^2 + L)*rate b 12 j := by
  have hb' := zero_lt_one.trans_le hb
  have ht := exp_radius (m := 15) hb' hd hD (by norm_num; exact h) j
  have ho := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have h₁ := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (b^3)^j)).trans
    (gain_rate hb (m := 3) (n := 12) (l := 15) (by decide) j)
  have h₂ := gain_rate hb (m := 20) (n := 12) hm j
  unfold truncation level
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (show C*(b^3)^j*(1-exp (-d))⁻¹*exp (-(d*radius D j)) =
        C*(1-exp (-d))⁻¹*((b^3)^j*exp (-(d*radius D j))) by ring).trans_le
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  · rw [mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (clipping_scale hb j) zero_le_two
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₂ hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
