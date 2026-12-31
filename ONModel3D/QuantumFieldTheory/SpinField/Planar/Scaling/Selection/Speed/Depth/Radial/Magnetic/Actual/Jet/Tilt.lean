module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tilt changes and decay of the boundary error in the interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Meet.Green (discount discount_pos discount_near)
open Real (exp log)

variable {γ γ' r : ℝ} {i R : ℕ}

theorem tilt (h : γ ≤ γ') (i : ℤ) : discount γ i ≤ discount γ' i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem next_weight (h : 0 ≤ γ) (i R : ℕ) :
    discount γ (((i+1:ℕ):ℤ)-R) ≤ exp γ * discount γ ((i:ℤ)-R) :=
  discount_near h (by omega)

theorem fade (hr : r ∈ Set.Ico (0:ℝ) 1) :
    ∃ c > (0:ℝ), ∀ γ < c, ∀ R i : ℕ, R ≤ 2*i →
      discount γ (-(R:ℤ))*r^i ≤ exp (-(c*R)) := by
  let a := (r+1)/2
  have ha : 0 < a := by unfold a; linarith only [hr.1]
  have hl : r ≤ a := by unfold a; linarith only [hr.2]
  have hu : a < 1 := by unfold a; linarith only [hr.2]
  have hv := Real.log_neg ha hu
  refine ⟨-log a/4,by linarith only [hv],fun γ hγ R i hi => ?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hl i)
    (discount_pos γ (-(R:ℤ))).le).trans ?_
  have he : a^i = exp (i*log a) := by rw [Real.exp_natCast_mul,Real.exp_log ha]
  rw [he,discount,Int.natAbs_neg,Int.natAbs_natCast,← Real.exp_add,Real.exp_le_exp]
  have hm : (R:ℝ) ≤ 2*i := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right hγ.le (Nat.cast_nonneg R),
    mul_le_mul_of_nonpos_right hm hv.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
