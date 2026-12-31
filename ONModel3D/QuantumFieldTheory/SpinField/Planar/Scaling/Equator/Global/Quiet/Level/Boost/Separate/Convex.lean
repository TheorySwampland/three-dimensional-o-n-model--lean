module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A discrete logarithmic convexity estimate that also allows vanishing terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate

open Filter Real
open scoped Topology

variable {n : ℕ} {f : ℕ → ℝ}

private theorem maximum (hf : ∀ i, 0 ≤ f i) (h₀ : f 0 ≤ 1) (hn : f n ≤ 1)
    (hr : ∀ i, i+2 ≤ n → f (i+1)^2 ≤ f i * f (i+2)) :
    ∀ i, i ≤ n → f i ≤ 1 := by
  have step (i : ℕ) (hi : i+1 ≤ n) (h : 1 < f (i+1)) : f i < f (i+1) := by
    induction i with
    | zero => exact h₀.trans_lt h
    | succ i ih =>
      by_contra! he
      have h₁ : 1 < f (i+1) := h.trans_le he
      have h₂ := mul_lt_mul_of_pos_right (ih (by omega) h₁) (zero_lt_one.trans h₁)
      have h₃ := mul_le_mul_of_nonneg_left he (hf i)
      exact (hr i hi).not_gt (by rw [sq]; exact h₃.trans_lt h₂)
  intro i hi
  by_contra! he
  have grow (j : ℕ) (hj : i ≤ j) (hk : j ≤ n) : 1 < f j := by
    induction j, hj using Nat.le_induction with
    | base => exact he
    | succ j hj ih =>
      have h := ih (by omega)
      cases j with
      | zero => exact (h₀.not_gt h).elim
      | succ j =>
        have h₁ := step j (by omega) h
        by_contra! h₂
        have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h.le) (hf j)
        have h₄ := mul_lt_mul_of_pos_right h₁ (zero_lt_one.trans h)
        exact (hr j hk).not_gt (by rw [sq]; exact h₃.trans_lt h₄)
  exact hn.not_gt (grow n hi le_rfl)

def barrier (n : ℕ) (A B D : ℝ) (i : ℕ) :=
  A - B*i + i*((n:ℝ)-i)*D

theorem convex {A B D : ℝ} (hf : ∀ i, 0 ≤ f i)
    (h₀ : f 0 ≤ exp A) (hn : f n ≤ exp (A-B*n))
    (hr : ∀ i, i+2 ≤ n → f (i+1)^2 ≤ exp (2*D) * f i * f (i+2)) :
    ∀ i, i ≤ n → f i ≤ exp (barrier n A B D i) := by
  let w := barrier n A B D
  let g := fun i => f i * exp (-w i)
  have equiv (i) : g i ≤ 1 ↔ f i ≤ exp (w i) := by
    unfold g
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  have h (i) (hi : i+2 ≤ n) : g (i+1)^2 ≤ g i * g (i+2) := by
    have hb : 2*D + (-w (i+1) + -w (i+1)) = -w i + -w (i+2) := by
      simp only [w,barrier,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring
    unfold g
    rw [mul_pow,sq (exp _),← exp_add]
    refine (mul_le_mul_of_nonneg_right (hr i hi) (exp_pos _).le).trans_eq ?_
    calc
      _ = f i * f (i+2) * (exp (2*D) * exp (-w (i+1) + -w (i+1))) := by ring
      _ = _ := by rw [← exp_add,hb,exp_add]; ring
  have hZ : w 0 = A := by simp [w,barrier]
  have hN : w n = A-B*n := by simp [w,barrier]
  exact fun i hi => (equiv i).mp (maximum (f := g)
    (fun j => mul_nonneg (hf j) (exp_pos _).le)
    ((equiv 0).mpr (by rw [hZ]; exact h₀)) ((equiv n).mpr (by rw [hN]; exact hn)) h i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate
end
