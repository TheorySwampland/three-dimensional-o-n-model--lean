module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Iteration of the washing estimate along the finitely many available
forward times. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

theorem wash_iteration {d c τ ε : ℝ} {M m J : ℕ}
    (hd : 0 < d) (hd' : d ≤ 1 / 4) (hM : 1 ≤ M)
    (hsmall : d ^ c ≤ 1 / 2) (hpay : 4 * (M : ℝ) ≤ c * (m : ℝ))
    (B : ℕ → ℝ → ℝ) (hB : ∀ i u, B i u ≤ 1)
    (hstep : ∀ t < m, ∀ i ≤ t * J,
      B i (τ + 2 * ε * (t : ℝ)) ≤
        d ^ c * (⨆ j : Fin (J + 1), B (i + (j : ℕ)) (τ + 2 * ε * ((t + 1 : ℕ) : ℝ))) +
          d ^ (3 * M)) :
    B 0 τ ≤ d ^ (2 * M) := by
  let threshold (t : ℕ) := τ + 2 * ε * (t : ℝ)
  let r := d ^ c
  let e := d ^ (3 * M)
  have hr : 0 ≤ r := Real.rpow_nonneg hd.le _
  have he : 0 ≤ e := pow_nonneg hd.le _
  have hiter (s t i : ℕ) (ht : t + s ≤ m) (hi : i ≤ t * J) :
      B i (threshold t) ≤ r ^ s + 2 * e := by
    induction s generalizing t i with
    | zero =>
      rw [pow_zero]
      exact (hB _ _).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two he))
    | succ s ih =>
      have hmax : (⨆ j : Fin (J + 1), B (i + (j : ℕ)) (threshold (t + 1))) ≤ r ^ s + 2 * e := by
        apply ciSup_le
        intro j
        apply ih (t + 1) (i + (j : ℕ)) (by omega)
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add hi (Nat.le_of_lt_succ j.isLt)
      have hnext := hstep t (by omega) i hi
      change B i (threshold t) ≤
        r * (⨆ j : Fin (J + 1), B (i + (j : ℕ)) (threshold (t + 1))) + e at hnext
      refine hnext.trans ((add_le_add (mul_le_mul_of_nonneg_left hmax hr) le_rfl).trans ?_)
      rw [pow_succ, mul_add, mul_comm (r ^ s) r]
      have hsmall' : r ≤ 1 / 2 := hsmall
      have herror := mul_le_mul_of_nonneg_right hsmall' (mul_nonneg zero_le_two he)
      linarith only [herror]
  have hd₁ : d ≤ 1 := hd'.trans (by norm_num)
  have hn : r ^ m ≤ e := by
    change (d ^ c) ^ m ≤ d ^ (3 * M)
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hd hd₁
    push_cast
    linarith only [hpay, Nat.cast_nonneg (α := ℝ) M]
  have hdM : d ^ M ≤ 1 / 4 := by
    have h := pow_le_pow_of_le_one hd.le hd₁ hM
    rw [pow_one] at h
    exact h.trans hd'
  have hf : B 0 τ ≤ r ^ m + 2 * e := by
    simpa only [threshold, Nat.cast_zero, mul_zero, add_zero] using
      hiter m 0 0 (by simp) (by simp)
  calc
    _ ≤ e + 2 * e := hf.trans (add_le_add hn le_rfl)
    _ = d ^ (2 * M) * (3 * d ^ M) := by
      change d ^ (3 * M) + 2 * d ^ (3 * M) = _
      rw [show 3 * M = 2 * M + M by omega, pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hd.le _) (by linarith only [hdM])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
