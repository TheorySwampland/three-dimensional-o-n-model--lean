module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Step

/-! Two-sided bounds for the first repetition. They are homogeneous in the total mass and hold also for a vanishing weight system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision

open Polynomial Filter
open scoped Topology
variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {i : I} {k n : ℕ}

theorem loss_le (hw : 0 ≤ w) (S : Finset I) (n : ℕ) :
    2*(mass w S^(n+2) - draw w S (n+2)) ≤
      ((n:ℝ)+2)*((n:ℝ)+1) * square w S * mass w S^n := by
  induction n with
  | zero =>
    have h := gap_one w S
    rw [gap,one] at h
    norm_num
    linarith only [h]
  | succ n ih =>
    have h := gap_le hw S (n+1)
    rw [gap,Nat.cast_succ,pow_succ] at h
    rw [Nat.cast_succ,pow_succ _ (n+2),pow_succ _ n]
    linarith only [h,mul_le_mul_of_nonneg_right ih (mass_nonneg hw S)]

theorem loss_ge (hw : 0 ≤ w) (S : Finset I) (n : ℕ) :
    (n:ℝ)*(n-1) * square w S * draw w S n ≤
      2*mass w S*(mass w S + (n:ℝ)*Real.sqrt (square w S)) *
        (mass w S^n - draw w S n) := by
  induction n with
  | zero => simp [draw_zero]
  | succ n ih =>
    have hs := mass_nonneg hw S
    have hd := square_nonneg w S
    have ht := Real.sqrt_nonneg (square w S)
    have he := step_le hw S n
    have hg := gap_lower hw S n
    rw [gap] at hg
    have hc := sub_nonneg.mpr (draw_le hw S (n+1))
    rw [pow_succ] at hc
    have h₁ := mul_le_mul_of_nonneg_left he
      (show 0 ≤ ((n:ℝ)+1)*n*square w S by positivity)
    have h₂ := mul_le_mul_of_nonneg_left ih hs
    have h₃ := mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two hs)
    have h₄ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hs) ht) hc
    rw [Nat.cast_succ,pow_succ]
    linarith only [h₁,h₂,h₃,h₄]

theorem square_eq (w : I → ℝ) (S : Finset I) :
    square w S = draw w S 1 ^ 2 - draw w S 2 := by
  have h := gap_one w S
  rw [gap,← one] at h
  exact h.symm.trans (by rw [sq])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision
end
