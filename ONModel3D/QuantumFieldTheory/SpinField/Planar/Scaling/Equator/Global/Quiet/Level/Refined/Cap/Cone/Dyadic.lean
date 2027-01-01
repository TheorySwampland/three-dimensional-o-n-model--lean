module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Testing the radial filter at dyadic distances gives constants independent of the chosen exterior collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone

open Filter Set Real
open scoped Topology InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {u v x : H} {a b C d : ℝ} {N : ℕ}

def level (n : ℕ) : ℝ := 2*2^n

theorem level_ge (n : ℕ) : 2 ≤ level n :=
  le_mul_of_one_le_right zero_le_two (one_le_pow₀ one_le_two)

theorem level_pow (n : ℕ) (d : ℝ) : level n ^ d = 2^d * (2^d : ℝ)^n := by
  rw [level,mul_rpow zero_le_two (by positivity),← rpow_natCast_mul zero_le_two,
    mul_comm (n:ℝ) d,rpow_mul_natCast zero_le_two]

theorem paired (hn : 2*d+2 ≤ N) :
    (2:ℝ)^d * 2^(d-(N:ℝ)) ≤ (1/2:ℝ)^2 := by
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans_eq
    (show (2:ℝ)^(-(2:ℝ)) = (1/2:ℝ)^2 by
      rw [Real.rpow_neg zero_le_two,Real.rpow_two]; norm_num)
  linarith only [hn]

def fee (C d : ℝ) := 2*(C*2^d)*(1+2^d)

theorem dyadic [CompleteSpace H] (hA : ∀ y z, ⟪y,A z⟫_ℂ = ⟪A y,z⟫_ℂ)
    (hc : ∀ x, ‖A x‖ ≤ ‖x‖) (hC : 0 ≤ C) (hd : 0 ≤ d) (hN : 2*d+2 ≤ N)
    {f : ℕ → H} (hf : ∀ n, ‖f n‖ ≤ C*(level n)^d)
    (he : ∀ n, ‖A (A (f n)) - v‖ ≤ C*(level n)^(d-(N:ℝ))) :
    ∃ y : H, A y = v ∧ ‖y‖ ≤ C*2^d + fee C d ∧
      ∀ n : ℕ, ‖A (f n)-y‖ ≤ fee C d * (1/2:ℝ)^n := by
  refine bounded hA hc (by positivity) (one_le_rpow one_le_two hd) (by positivity)
    (paired hN) (fun n => (hf n).trans_eq ?_) (fun n => (he n).trans ?_)
  · rw [level_pow,mul_assoc]
  rw [level_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le one_le_two (sub_le_self _ (Nat.cast_nonneg N))) hC)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
