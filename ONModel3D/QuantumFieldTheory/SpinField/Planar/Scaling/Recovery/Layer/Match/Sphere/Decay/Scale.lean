module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conversion of the leading and improved radial powers to the
two distance estimates used in the block sum. The gain parameter
here is half the increase in the radial exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open Critical

abbrev CellPowers (μ : FieldLaw 2) (Δ α c r : ℝ) (X U : Row) :=
  Powers μ Δ (2*Δ) (2*Δ + 2*α) c r (X.anchor Δ) (U.anchor Δ)

def scaleAt (k : ℝ) (hk : 0 < k) : Spacing := ⟨16 / k,div_pos (by norm_num) hk⟩

namespace Decay

variable {Δ α b k : ℝ}

theorem rpow_sq (b : ℝ) (hb : 0 < b) (Δ : ℝ) : (b^Δ)^2 = b^(2*Δ) := by
  rw [sq,← Real.rpow_add hb,two_mul]

theorem power_sq (hΔ : Δ ≤ 1) (hb : 1 ≤ b) : (b^Δ)^2 ≤ b^2 :=
  pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hb) _)
    ((Real.rpow_le_rpow_of_exponent_le hb hΔ).trans_eq (Real.rpow_one _)) 2

theorem leading (hΔ : Δ ≤ 1) (hb : 0 < b) (hk : 0 < k) (hkb : k ≤ 16*b) :
    (b^Δ)^2 * (16/k)^(2*Δ) ≤ 16^2*b^2/k^2 := by
  rw [← rpow_sq _ (by positivity),← mul_pow,← Real.mul_rpow hb.le (by positivity)]
  have hm : 1 ≤ b * (16/k) := by
    rw [← mul_div_assoc,one_le_div hk,mul_comm]
    exact hkb
  refine (power_sq hΔ hm).trans_eq ?_
  rw [mul_pow,div_pow]
  ring

theorem improved (hΔ : Δ ≤ 1) {b t : ℕ} (ht : 0 < t) (hb : t ≤ b) (α : ℝ) :
    ((b:ℝ)^Δ)^2 * (16/(t:ℝ))^(2*Δ + 2*α) ≤
      (16^2 * ((16:ℝ)^α)^2) * saving α b t := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr (ht.trans_le hb)
  have hk : (t:ℝ) ≤ 16 * b := by linarith only [hp,show (t:ℝ) ≤ b from Nat.cast_le.mpr hb]
  rw [Real.rpow_add (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (leading hΔ hb' hp hk)
    (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
  rw [← rpow_sq _ (by positivity),Real.div_rpow (by norm_num) hp.le,saving,
    div_pow,div_pow]
  ring

end Decay
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
