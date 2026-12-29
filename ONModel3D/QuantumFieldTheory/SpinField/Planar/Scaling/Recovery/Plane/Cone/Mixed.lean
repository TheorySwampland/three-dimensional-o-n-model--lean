module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Estimate
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Recover the centered mixed difference from the bounds in the two lattice diagonal directions. No joint spectral representation is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed

private theorem scale_bound (L : ℕ) :
    (1/2:ℝ)^Nat.log 2 (L+1) ≤ 2/(L+1) := by
  have hd := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L+1)
  rw [pow_succ'] at hd
  rw [one_div,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hd.le

theorem equal (f : ℕ → ℕ → ℝ) (m L : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i j, |f i j| ≤ C)
    (hx : ∀ h i j : ℕ, |(dx h ^ (4*m)) f i j| ≤ C * ((h:ℝ)/(L+1))^(4*m))
    (hy : ∀ h i j : ℕ, |(dy h ^ (4*m)) f i j| ≤ C * ((h:ℝ)/(L+1))^(4*m))
    (i j : ℕ) :
    |(dx 1 ^ m * dy 1 ^ m) f i j| ≤ C * (4096 / (L+1))^(2*m) := by
  let d := Nat.log 2 (L+1)
  have hd : 1 * 2^d ≤ L+1 := by
    rw [one_mul]
    exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  rw [show 4*m = 2*(2*m) by omega] at hx hy
  have hw := estimate hc hf hx hy d 1 hd m 0 m 0 i j (by omega) (by omega) (by omega)
  rw [value_single, show m+0+m+0 = 2*m by omega, Nat.zero_add] at hw
  refine hw.trans ?_
  calc
    _ ≤ C * 2048^(2*m) * (2/((L:ℝ)+1))^(2*m) :=
      mul_le_mul_of_nonneg_left
        ((weight_start d (2*m)).trans (pow_le_pow_left₀ (by positivity) (scale_bound L) _))
        (by positivity)
    _ = _ := by
      rw [mul_assoc,← mul_pow,show (2048:ℝ)*(2/(L+1)) = 4096/(L+1) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed
end
