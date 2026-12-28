module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cancel the magnetic time unit before the iteration. Only
the power of the geometric scale ratio remains in the error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

variable {u x y G K C M τ Γ l n : ℝ} {m : ℕ}

theorem normalize (hu : 0 ≤ u) (hg : 0 ≤ G) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (ht : 0 < τ) (hΓ : 0 < Γ) (hn : n ≤ 343 * u^3)
    (h : Γ * (l * x) ≤ K * (Real.exp 1 * (2*M/(τ/Γ)*y) +
      (τ/Γ)^m * (n * (C * u^3 * G * Γ^(m+1))))) :
    l * x ≤ K * Real.exp 1 * (2*M) * (1/τ) * y + (K * 343 * C) * u^6 * τ^m * G := by
  have he := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ C*u^3*G*Γ^(m+1) by positivity)
  apply le_of_mul_le_mul_left _ hΓ
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (by positivity))) hk).trans_eq ?_)
  rw [pow_succ,div_pow]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
