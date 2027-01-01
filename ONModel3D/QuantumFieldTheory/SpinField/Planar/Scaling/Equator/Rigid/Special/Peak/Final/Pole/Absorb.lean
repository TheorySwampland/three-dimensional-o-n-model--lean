module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Band.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Absorb the remote power loss before applying the common dyadic interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole

open Real Set

variable {a b C K s : ℝ} {n m j : ℕ} {f : ℝ → ℝ}

theorem absorb (hn : 1 ≤ n) (hs : (1/2:ℝ)^(80*n+160) ≤ s) :
    (((2:ℝ)^n)^512)⁻¹ ≤ s^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 2)
  rw [← pow_mul,← pow_mul,one_div,inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

theorem absorb_sum (hn : 1 ≤ n) (hs : (1/2:ℝ)^(80*n+160) ≤ s) (hK : 0 ≤ K) :
    K*(((2:ℝ)^n)^16*s^2 + (((2:ℝ)^n)^512)⁻¹) ≤
      (2*K)*((2:ℝ)^n)^16*s^2 := by
  have h := (absorb hn hs).trans (le_mul_of_one_le_left (sq_nonneg s)
    (one_le_pow₀ (one_le_pow₀ one_le_two) : 1 ≤ ((2:ℝ)^n)^16))
  linarith only [mul_le_mul_of_nonneg_left h hK]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole
end
