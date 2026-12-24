module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-! Geometric decay with a smaller rate cannot be dominated by decay with a larger
rate and a small additive error, uniformly in the time step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

theorem exp_neg_two_mul_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) : Real.exp (-(2 * δ)) ≤ 1 - δ := by
  have h2 := Real.add_one_le_exp (2 * δ)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - δ)]

theorem exists_rate_error {θ A C : ℝ} (hθ : θ < 1) (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → δ * θ ≤ 1 →
      ¬∀ m : ℕ, (1 - δ * θ) ^ (2 * m) * A ≤ (1 - δ) ^ (2 * m) * C + ε := by
  let s := C / (2 * (1 - θ) * A)
  have hs : 0 ≤ s := by
    have := sub_pos.mpr hθ
    positivity
  refine ⟨A * Real.exp (-(4 * (s + 1))) / 2, by positivity, fun δ h0 h1 h2 h => ?_⟩
  let m := ⌈s / δ⌉₊
  have hm : s ≤ m * δ := by
    have := Nat.le_ceil (s / δ)
    rwa [div_le_iff₀ h0] at this
  have hm' : m * δ ≤ s + 1 := by
    have h3 := (Nat.ceil_lt_add_one (div_nonneg hs h0.le)).le
    have h4 := mul_le_mul_of_nonneg_right h3 h0.le
    rw [add_mul, div_mul_cancel₀ _ h0.ne'] at h4
    change (m : ℝ) * δ ≤ _ at h4
    linarith
  have hδ : 0 < 1 - δ := by linarith
  have h5 : (1 - δ) ^ (2 * m) * (1 + 2 * s * (1 - θ)) ≤ (1 - δ * θ) ^ (2 * m) := by
    have h6 : (1 - δ) * (1 + δ * (1 - θ)) ≤ 1 - δ * θ := by
      nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hθ.le)]
    have h7 : 0 ≤ δ * (1 - θ) := mul_nonneg h0.le (sub_nonneg.mpr hθ.le)
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hδ.le (by linarith)) h6 (2 * m))
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos hδ _).le
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) (2 * m))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hθ.le)]
  have h8 : 2 * s * (1 - θ) * A = C := by
    have := (sub_pos.mpr hθ).ne'
    simp only [s]
    field_simp
  have h9 := (mul_le_mul_of_nonneg_right h5 hA.le).trans (h m)
  have h10 : Real.exp (-(4 * (s + 1))) ≤ (1 - δ) ^ (2 * m) := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le h0.le h1) (2 * m))
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith
  have h11 : (1 - δ) ^ (2 * m) * (1 + 2 * s * (1 - θ)) * A =
      (1 - δ) ^ (2 * m) * A + (1 - δ) ^ (2 * m) * C := by
    rw [← h8]
    ring
  rw [h11] at h9
  have h12 := mul_le_mul_of_nonneg_right h10 hA.le
  have h13 : 0 < A * Real.exp (-(4 * (s + 1))) := by positivity
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
