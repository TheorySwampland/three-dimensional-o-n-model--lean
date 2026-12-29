module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Absorb the cost of at most four times the target order in the terminal estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed

theorem terminal {m k n : ℕ} (d j : ℕ) (hk : k ≤ 4*m) (hn : n ≤ 4*m)
    {C : ℝ} (hc : 0 ≤ C) :
    2^k * (C * ((1/2:ℝ)^d)^(2*m)) ≤ C * 2048^m * weight d m n j := by
  calc
    _ ≤ 2^(4*m) * (C * ((1/2:ℝ)^d)^(2*m)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = C * 2048^m * ((1/4:ℝ)^d / 128)^m := by
      have hq : ((1/2:ℝ)^d)^2 = (1/4:ℝ)^d := by
        rw [← pow_mul,mul_comm d,pow_mul]
        norm_num
      rw [pow_mul (2:ℝ) 4 m,pow_mul ((1/2:ℝ)^d) 2 m,hq,div_pow _ (128:ℝ) m,
        show (2:ℝ)^4 = 16 by norm_num, show (2048:ℝ) = 16*128 by norm_num,mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_floor _ _ _ _ hn) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed
end
