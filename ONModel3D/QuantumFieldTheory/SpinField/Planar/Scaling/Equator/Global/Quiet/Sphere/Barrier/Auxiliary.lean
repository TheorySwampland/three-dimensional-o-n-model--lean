module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove the terminal norm from a cut estimate. At a larger
auxiliary radius either the weak cubic tail applies, or the positive
curvature controls the entire omitted reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

private theorem length_bound {R : ℝ} (hR : 1 ≤ R) (m : ℕ) : R ≤ R^(m+1) := by
  rw [pow_succ]
  exact le_mul_of_one_le_left (zero_le_one.trans hR) (one_le_pow₀ hR)

theorem auxiliary {s R L A B C D : ℝ} {m : ℕ} (f : ∀ r : ℝ, 0 < r → ℝ)
    (hs : 0 ≤ s) (hR : 0 < R) (hL : 0 < L) (h₁ : 1 ≤ R) (hl : R ≤ L)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (weak : ∀ {r : ℝ} (hr : 0 < r), R ≤ r → r ≤ L → s*r^2 ≤ 1 →
      f L hL - f r hr ≤ B / r^3)
    (near : ∀ {r : ℝ} (hr : 0 < r), R ≤ r →
      f r hr - f R hR ≤ A / R^(m+(m+1)*4) * (C*r^3))
    (far : 0 < s → f L hL - f R hR ≤ A / R^(m+(m+1)*4) * (D/s^2)) :
    f L hL - f R hR ≤ (A*C + A*D + B) / R^m := by
  let T := R^(m+1)
  have ht : R ≤ T := length_bound h₁ m
  have ht₁ := h₁.trans ht
  have ht₀ := hR.trans_le ht
  have hpow : R^(m+(m+1)*4) = R^m * T^4 := by rw [pow_add,pow_mul]
  rw [hpow] at near far
  have hq {r : ℝ} (hr : 0 < r) (hx : R ≤ r) (hy : r ≤ T) :
      f r hr - f R hR ≤ A*C / R^m := by
    have he := (pow_le_pow_left₀ hr.le hy 3).trans (pow_le_pow_right₀ ht₁ (by decide : 3 ≤ 4))
    refine (near hr hx).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he hc.le) (by positivity)).trans_eq ?_)
    field_simp
  rw [add_div,add_div]
  rcases le_total L T with h|h
  · exact (hq hL hl h).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  by_cases hu : s*T^2 ≤ 1
  · have he : R^m ≤ T^3 :=
      (pow_le_pow_right₀ h₁ (Nat.le_succ m)).trans (length_bound ht₁ 2)
    have hw := (weak ht₀ ht h hu).trans (div_le_div_of_nonneg_left hb.le (by positivity) he)
    have hx := hq ht₀ ht le_rfl
    linarith only [hw,hx,show 0 ≤ A*D/R^m by positivity]
  have hp := (lt_of_not_ge hu).le
  have hs' : 0 < s := by
    rcases hs.eq_or_lt with h₀|h₀
    · rw [← h₀,zero_mul] at hp
      exact False.elim (one_ne_zero (le_antisymm hp zero_le_one))
    · exact h₀
  have hd' : D / s^2 ≤ D*T^4 := by
    have hx := pow_le_pow_left₀ zero_le_one hp 2
    rw [one_pow,mul_pow,← pow_mul] at hx
    rw [div_le_iff₀ (by positivity)]
    rw [mul_right_comm,mul_assoc]
    exact le_mul_of_one_le_right hd.le hx
  refine (far hs').trans ((mul_le_mul_of_nonneg_left hd' (by positivity)).trans ?_)
  have he : A / (R^m*T^4) * (D*T^4) = A*D/R^m := by field_simp
  rw [he]
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
