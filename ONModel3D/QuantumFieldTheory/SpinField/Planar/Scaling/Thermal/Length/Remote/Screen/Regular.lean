module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Violation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Scale

/-! Dyadic comparisons away from the outer radius suffice for
all smaller lattice radii. The final bounded range uses only
monotonicity of the susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical
open NonGaussian (betaChi)

variable {β p B : ℝ} {D i : ℕ}

theorem regular (hb : β ∈ Set.Ioc 0 betaChi) (hp : 0 ≤ p) (hD : 2 ≤ D)
    (h : ∀ j < i, D*2^j ≤ 2^i →
      X β (2^j) ≤ B * ((↑(2^j:ℕ):ℝ) / (↑(2^i:ℕ):ℝ))^p * X β (2^i)) :
    NonGaussian.Charge.Regular (X β) p (max ((D:ℝ)^p) (4*slidingConstant*B)) (2^i) := by
  intro r hr hr'
  have hx := positive hb (2^i)
  have h₀ : 0 < (↑(2^i:ℕ):ℝ) := by positivity
  have h₁ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  let j := Nat.log 2 r
  have hj : 2^j ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hj' : r ≤ 2*2^j := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) r).le
  rcases le_or_gt (D*2^j) (2^i) with he|he
  · have hij : j < i := by
      refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
      rw [pow_succ']
      exact (Nat.mul_le_mul_right _ hD).trans he
    have hc : 0 < 4*slidingConstant := mul_pos (by norm_num) slidingConstant_pos
    have hl := Current.Twist.Row.Jump.scale hb (show 1 ≤ 2^j from one_le_pow₀ one_le_two)
      (by decide : 1 ≤ 2)
    norm_num only [Nat.cast_ofNat,show (2:ℝ)^2 = 4 by norm_num] at hl
    have hu := (mono hb hj').trans (hl.trans
      (mul_le_mul_of_nonneg_left (h j hij he) hc.le))
    rw [← mul_assoc,← mul_assoc] at hu
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ hx.le)
    exact mul_le_mul (le_max_right ..)
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) h₀.le) hp)
      (by positivity) ((show 0 ≤ (D:ℝ)^p by positivity).trans (le_max_left ..))
  have hs : 1 ≤ (D:ℝ) * ((r:ℝ) / (↑(2^i:ℕ):ℝ)) := by
    rw [← mul_div_assoc,one_le_div h₀]
    exact_mod_cast he.le.trans (Nat.mul_le_mul_left D hj)
  have hv := Real.one_le_rpow hs hp
  rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity)] at hv
  exact (mono hb hr').trans (le_mul_of_one_le_left hx.le
    (hv.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
