module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Edge.Weight

/-! Compare the coefficients from the one- and two-edge estimates
before collecting the terms of the physical pair test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E]

def budget (g : NonGaussian.Bridge.Graph I E) (v a b : I → ℝ) (P N : List (Bool × I)) : ℝ :=
  mass g v * (8 * ((P.length + N.length + 3).factorial : ℝ)) * load a b P N

variable {g : NonGaussian.Bridge.Graph I E} {v a b : I → ℝ} {hv : 0 ≤ v} {r : ℝ}
  {P N : List (Bool × I)} {S : Set I} {i j : I}

theorem budget_nonneg (h : Frame g v hv a b r P N S) : 0 ≤ budget g v a b P N :=
  mul_nonneg (mul_nonneg (mass_pos g v).le (by positivity)) h.load_nonneg

theorem one_budget (h : Frame g v hv a b r P N S) :
    mass g v * (2 * ((P.length+N.length+1).factorial : ℝ)) * load a b P N ≤
      budget g v a b P N :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (by norm_num) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      (Nat.cast_nonneg _) (by norm_num)) (mass_pos g v).le) h.load_nonneg

theorem budget_fee (h : Frame g v hv a b r P N S) :
    4 * budget g v a b P N ≤ mass g v * fee (P.length + N.length) * load a b P N := by
  unfold budget fee
  rw [← mul_assoc, mul_left_comm (4 : ℝ), ← mul_assoc (4 : ℝ), show (4 : ℝ) * 8 = 32 by norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (by norm_num))
    (mass_pos g v).le) h.load_nonneg

theorem same_layer (h : Frame g v hv a b r P N S) (hi : i ∈ S) (hj : j ∈ S) (c : Bool) :
    response (double g v hv) 1 (c,i) (c,j) ≤ response g 1 i j + r^2 := by
  simpa only [ite_true] using h.pair (c,i) (c,j) hi hj

theorem cross_layer (h : Frame g v hv a b r P N S) (hi : i ∈ S) (hj : j ∈ S)
    {c d : Bool} (hne : c ≠ d) :
    response (double g v hv) 1 (c,i) (d,j) ≤ r^2 := by
  simpa only [ite_eq_right hne, zero_add] using h.pair (c,i) (d,j) hi hj

theorem fourth (h : Frame g v hv a b r P N S) (i j : I) :
    budget g v a b P N * r ^ 4 ≤ budget g v a b P N * (response g 1 i j + r ^ 2) * r ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (response_nonneg g 1 i j)) (budget_nonneg h)) (sq_nonneg r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair
end
