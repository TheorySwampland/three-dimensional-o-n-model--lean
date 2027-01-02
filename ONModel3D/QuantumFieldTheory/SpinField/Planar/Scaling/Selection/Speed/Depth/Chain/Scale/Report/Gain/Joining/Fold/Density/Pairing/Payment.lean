module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Stable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the uniform two-box constant in the small exponential and reserve the requested additive accuracy before selecting the two predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Filter Real
open scoped Topology

variable {C A ε : ℝ}

theorem factor (hε : 0 < ε) (hC : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop, (1+exp (ε/2*j))*C ≤ exp (ε*j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*C/(ε/2))]
    with j hj
  have he := (div_le_iff₀ (half_pos hε)).mp hj
  have hh : 2*C ≤ exp (ε/2*j) :=
    le_trans (by linarith only [he] : 2*C ≤ ε/2*j+1) (add_one_le_exp _)
  have hk : 1 ≤ exp (ε/2*j) := one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ (exp (ε/2*j)+exp (ε/2*j))*C :=
      mul_le_mul_of_nonneg_right (add_le_add hk le_rfl) (zero_le_one.trans hC)
    _ = exp (ε/2*j)*(2*C) := by ring
    _ ≤ exp (ε/2*j)*exp (ε/2*j) := mul_le_mul_of_nonneg_left hh (exp_pos _).le
    _ = exp (ε*j) := by rw [← exp_add]; congr 1; ring

theorem payment (hA : 0 ≤ A) (M : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    exp (-(M+2*A+2)*j)*exp (A*j)^2 + 2*exp (-(M+2*A+2)*j)*exp (A*j) ≤
      exp (-M*j) := by
  have hk : 1 ≤ exp (A*j) := one_le_exp_iff.mpr (by positivity)
  have hl : (3:ℝ) ≤ exp (2*j) := le_trans
    (by have h₁ := (Nat.one_le_cast (α := ℝ)).mpr hj; linarith only [h₁]) (add_one_le_exp _)
  calc
    _ ≤ exp (-(M+2*A+2)*j)*exp (A*j)^2 + 2*exp (-(M+2*A+2)*j)*exp (A*j)^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_self_pow₀ hk (by decide : 2 ≠ 0))
        (by positivity))
    _ = 3*(exp (-(M+2*A+2)*j)*exp (A*j)^2) := by ring
    _ ≤ exp (2*j)*(exp (-(M+2*A+2)*j)*exp (A*j)^2) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = exp (-M*j) := by
      rw [sq,← exp_add,← exp_add,← exp_add]
      congr 1
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
