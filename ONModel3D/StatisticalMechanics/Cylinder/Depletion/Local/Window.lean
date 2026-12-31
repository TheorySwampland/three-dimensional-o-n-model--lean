module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The box of starts has volume `(6*n+1)^3`. Its negative exponential
pays for the transfer factor for a window of radius `5*n`, the clipping
bound, and an arbitrary prescribed exponential in the length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

variable {κ τ K : ℝ}

theorem window_bound (hκ : 0 < κ) (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n)
    (hk : (K + 21 + 6*τ) / κ ≤ n) :
    Real.exp (κ * ((5*n:ℕ):ℝ)^3) *
      (Real.exp (-(κ * (box (3*n)).card)) *
        ((box (3*n)).card * (3*(2*(τ*n))))) ≤ Real.exp (-K*n) := by
  rw [Pressure.box_card]
  push_cast
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ (x : ℝ) : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have h₂ : (2 * (3 * (n:ℝ)) + 1)^3 * (3*(2*(τ*n))) ≤
      Real.exp (3 * (2 * (3 * (n:ℝ)) + 1)) * Real.exp (3*(2*(τ*n))) := by
    refine mul_le_mul ?_ (h₁ _) (by positivity) (Real.exp_pos _).le
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (h₁ _) 3
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hk) (Nat.cast_nonneg n)
  have h₄ : 0 ≤ κ * (n:ℝ)^3 := by positivity
  have h₅ : 0 ≤ κ * (n:ℝ)^2 := by positivity
  have h₆ : 0 ≤ κ * n := by positivity
  linarith only [h₃,h₄,h₅,h₆,hκ,hn']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
