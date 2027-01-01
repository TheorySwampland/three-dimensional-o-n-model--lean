module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! An error against the final panel also controls each
successive increment in the spatial restoration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset Real

variable {N M i d s t : ℕ} {B C D c a : ℝ}

variable {U : ℕ → ℝ} {A : ℝ}

theorem endpoint (hc : 0 < c) (ha : 0 < a) (ha' : a ≤ 1) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (h : M ≤ s)
    (h₀ : ∀ i, M ≤ i → i ≤ s → |U i| ≤ D*(1+(i:ℝ))^d*(a^(t+1)*B))
    (h₁ : ∀ i, M ≤ i → i < s → |U s-U i| ≤ A*exp (-(c*i))*B) :
    |U s| ≤ (D+2*A)*overhead d t c*(1+(M:ℝ))^d*(a^t*B) := by
  refine accumulate hc ha ha' hB (by positivity) h U ?_ ?_
  · intro i hi hs
    exact (h₀ i hi hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
      (by positivity))
  intro i hi hs
  let b := A*exp (-(c*i))*B
  have hb : 0 ≤ b := by unfold b; positivity
  have hu : |U (i+1)-U s| ≤ b := by
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ s from hs) with he|he
    · rw [he,sub_self,abs_zero]
      exact hb
    rw [abs_sub_comm]
    refine (h₁ _ (by omega) he).trans ?_
    unfold b
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_succ i)) hc.le))) hA) hB
  refine ((abs_sub_le _ (U s) _).trans (add_le_add hu (h₁ _ hi hs))).trans ?_
  change b+b ≤ _
  rw [← two_mul]
  refine le_trans (le_of_eq (show 2*b = 2*A*(exp (-(c*i))*B) by unfold b; ring)) ?_
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left hD).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
