module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An inductive moment estimate with a common exponential rate.
Only the forcing term uses the preceding moment, whose estimate
can have its own constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

variable {p : ℕ} {a b C D : ℝ}

theorem reserve (hp : 0 < p) (ha : 0 ≤ a) (hab : a < b) (C : ℝ) :
    ∃ D ≥ (1:ℝ), a^p * D^p + C ≤ b^p * D^p := by
  have hd := sub_pos.mpr (pow_lt_pow_left₀ hab ha hp.ne')
  let D := max 1 (C / (b^p - a^p))
  have hD : 1 ≤ D := le_max_left _ _
  have h := (div_le_iff₀ hd).mp ((le_max_right _ _).trans (le_self_pow₀ hD hp.ne'))
  exact ⟨D,hD,by linarith only [h]⟩

theorem rate (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 1 ≤ D)
    (hc : a^p * D^p + C ≤ b^p * D^p) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n)
    {M : ℝ} (hM : 0 ≤ M) (h₀ : x 0 ≤ D * M)
    (hs : ∀ n, x (n+1)^p ≤ a^p * (x n)^p + C * (b^n * M)^p) :
    ∀ n, x n ≤ D * (b^n * M) := by
  have hD := zero_le_one.trans hd
  intro n
  induction n with
  | zero => rwa [pow_zero,one_mul]
  | succ n ih =>
    refine le_of_pow_le_pow_left₀ hp.ne' (by positivity) ((hs n).trans ?_)
    calc
      _ ≤ a^p * (D * (b^n * M))^p + C * (b^n * M)^p :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hx n) ih p) (pow_nonneg ha p)) _
      _ = (a^p * D^p + C) * (b^n * M)^p := by rw [mul_pow D,add_mul,mul_assoc]
      _ ≤ (b^p * D^p) * (b^n * M)^p :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [← mul_pow,← mul_pow,pow_succ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
