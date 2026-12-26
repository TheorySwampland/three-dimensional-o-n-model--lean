module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Pass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The derivative of the ordered product differs from right
multiplication by the sum of the squares by a dimension-free
error for bounded scaled generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

def squareSum (hR : IsType R) (L : ℕ+) (l : List (Axis N)) : Op d :=
  (l.map fun i => Y hR L 0 i ^ 2).sum

theorem squareSum_cons (hR : IsType R) (L : ℕ+) (i : Axis N) (l : List (Axis N)) :
    squareSum hR L (i :: l) = Y hR L 0 i ^ 2 + squareSum hR L l := by
  simp [squareSum]

theorem split_error (a : ℝ) (H A P S D : Op d) :
    (a • (H * A)) * P + H * D - a • (H * P * (A + S)) =
      H * (a • (A * P - P * A) + (D - a • (P * S))) := by
  rw [op_smul_mul, mul_add, mul_add, mul_sub H, op_mul_smul, op_mul_smul,
    mul_sub H, smul_add a (H * P * A) (H * P * S),
    smul_sub a (H * (A * P)) (H * (P * A))]
  simp only [mul_assoc]
  abel

def defect (L : ℕ+) (v : ℝ≥0) (K : ℝ) (n : ℕ) : ℝ :=
  (v:ℝ) * (n:ℝ)^2 * loss L v K

theorem defect_nonneg (L : ℕ+) (v : ℝ≥0) (K : ℝ) (n : ℕ) : 0 ≤ defect L v K n :=
  mul_nonneg (by positivity) (loss_nonneg _ _ _)

theorem defect_succ (L : ℕ+) (v : ℝ≥0) (K : ℝ) (n : ℕ) :
    (v:ℝ) * (n * loss L v K) + defect L v K n ≤ defect L v K (n+1) := by
  have h := loss_nonneg L v K
  unfold defect
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [show 0 ≤ (v:ℝ) * ((n:ℝ) + 1) * loss L v K by positivity]

theorem differential {hR : IsType R} (hK : Bounded hR L K) (hv : v ≠ 0)
    {l : List (Axis N)} (hl : l.Nodup) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ D : Op d, HasDerivAt (product R L v l) D t ∧
      ‖D - ((v:ℝ)*t) • (product R L v l t * squareSum hR L l)‖ ≤ defect L v K l.length := by
  induction l with
  | nil =>
    exact ⟨0, hasDerivAt_const _ _, by simp [squareSum, defect]⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨D, hd, he⟩ := ih hl
    refine ⟨((v:ℝ)*t) • (average R L v i t * Y hR L 0 i ^ 2) * product R L v l t +
      average R L v i t * D, (average_deriv hR L hv i t).fun_mul hd, ?_⟩
    rw [product_cons, squareSum_cons, split_error, List.length_cons]
    refine (left_contract (average_norm hR L v i t) _).trans
      ((norm_add_le _ _).trans ((add_le_add ?_ he).trans (defect_succ L v K l.length)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg v.coe_nonneg ht.1)]
    exact mul_le_mul (mul_le_of_le_one_right v.coe_nonneg ht.2) (product_change hK v hi ht)
      (norm_nonneg _) v.coe_nonneg

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
