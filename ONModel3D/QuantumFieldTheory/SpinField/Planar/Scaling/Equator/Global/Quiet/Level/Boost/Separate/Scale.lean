module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Use length m r and a mesh of exactly m k steps. The k-th plane has angle π/m at every refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate

open Filter Real
open scoped Topology

variable {m k : ℕ} {r c : ℝ}

theorem grid_angle (hm : 0 < m) (hk : 0 < k) :
    (k : ℝ) * (π / (↑(m*k) : ℝ)) = π / m := by
  rw [Nat.cast_mul]
  field_simp

theorem grid_cost (hm : 0 < m) (hk : 0 < k) (r : ℝ) :
    k * (π / (↑(m*k) : ℝ)) * (1+π) * (m*r) = π*(1+π)*r := by
  rw [grid_angle hm hk]
  field_simp

theorem initial_cost (hm : 0 < m) (hk : 0 < k) (hr : 0 < r) :
    (π / (↑(m*k) : ℝ))/2 * ((1+π)*(m*r)) ≤ π*(1+π)*r := by
  rw [← grid_cost hm hk]
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : 0 ≤ π/(↑(m*k):ℝ) := by positivity
  rw [mul_assoc _ (1+π)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (half_le_self h₂).trans (le_mul_of_one_le_left h₂ h₁)

theorem barrier_cut (hm : 0 < m) (hk : 0 < k) (hr : 0 < r) (A c : ℝ) :
    barrier (m*k) A (c*(m*r)^2/(↑(m*k):ℝ)) ((π/(↑(m*k):ℝ))^2*(m*r)/2) k ≤
      A + π^2*r - c*r^2*m := by
  have he : barrier (m*k) A (c*(m*r)^2/(↑(m*k):ℝ)) ((π/(↑(m*k):ℝ))^2*(m*r)/2) k =
      A - c*r^2*m + π^2*r/2 - π^2*r/(2*m) := by
    rw [barrier,Nat.cast_mul]
    field_simp
    ring
  rw [he]
  linarith only [show 0 ≤ π^2*r by positivity,show 0 ≤ π^2*r/(2*m) by positivity]

theorem intermediate (hm : 0 < m) (hk : 0 < k) (hr : 0 < r)
    {A : ℝ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (h₀ : f 0 ≤ exp A)
    (hn : f (m*k) ≤ exp (A-c*(m*r)^2))
    (ht : ∀ i, i+2 ≤ m*k → f (i+1)^2 ≤
      exp (2*((π/(↑(m*k):ℝ))^2*(m*r)/2)) * f i * f (i+2)) :
    f k ≤ exp (A + π^2*r - c*r^2*m) := by
  have hmk : 0 < m*k := mul_pos hm hk
  refine (convex (B := c*(m*r)^2/(↑(m*k):ℝ)) hf h₀ ?_ ht k
    (Nat.le_mul_of_pos_left k hm)).trans (exp_le_exp.mpr (barrier_cut hm hk hr A c))
  rwa [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hmk.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate
end
