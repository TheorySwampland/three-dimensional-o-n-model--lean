module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Window.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two strict exponent gaps leave room for the full reflected neighborhood and
make the heat reading negligible after normalization by the peak price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Filter

variable {A : ℝ} {k J : ℕ}

private theorem compare {a b : ℝ} (hab : a < b) (hA : 0 < A) (B : ℝ) :
    ∀ᶠ s : ℝ in atTop, B*s^a < A*s^b := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_gt_atTop (B/A)] with s hs ht
  rw [Real.rpow_sub hs,div_lt_iff₀' hA,← mul_div_assoc,
    lt_div_iff₀ (Real.rpow_pos_of_pos hs _)] at ht
  exact ht

theorem room_for_peak (hA : 0 < A) (hk : 0 < k) (D : ℝ) :
    ∀ᶠ s : ℝ in atTop, D < ((width s:ℝ)/k)^(95/32:ℝ) * (s^(-(47:ℝ)/16)/A) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have h := compare (by norm_num : (0:ℝ) < 95/32 + -(47:ℝ)/16)
    (by positivity : 0 < ((32*(k:ℝ))^(95/32:ℝ)*A)⁻¹) D
  filter_upwards [eventually_ge_atTop 32,h] with s hs ht
  have hs' : 0 < s := by linarith only [hs]
  have hu : s/(32*(k:ℝ)) ≤ (width s:ℝ)/k := by
    rw [div_le_div_iff₀ (by positivity) hk']
    linarith only [mul_le_mul_of_nonneg_right (width_bounds hs).2 hk'.le]
  rw [Real.rpow_zero,mul_one,Real.rpow_add hs'] at ht
  refine ht.trans_le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hu (by norm_num : (0:ℝ) ≤ 95/32)) (by positivity))
  rw [Real.div_rpow hs'.le (by positivity)]
  exact le_of_eq (by ring)

theorem cost_at_peak (hA : 0 < A) (hk : 0 < k) (hJ : 0 < J) (B : ℝ) :
    ∀ᶠ s : ℝ in atTop, B*s^(-3+1/32:ℝ) ≤
      (J:ℝ)⁻¹ * (s^(-(47:ℝ)/16)/A / (k:ℝ)^(95/32:ℝ)) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hJ' : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  filter_upwards [compare (by norm_num : (-3+1/32:ℝ) < -(47:ℝ)/16)
    (by positivity : 0 < (J:ℝ)⁻¹ / A / (k:ℝ)^(95/32:ℝ)) B] with s hs
  exact hs.le.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
