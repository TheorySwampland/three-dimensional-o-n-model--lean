module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sign sums in matrix-element averages

For each permutation the eight independent sign choices pick out diagonal
entries of a rotated tensor, or the two ordered entries of a single shear.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

namespace CubicAverage

private abbrev Signs := Fin 3 → Bool

private theorem sum_signs (f : Signs → ℝ) :
    (∑ s, f s) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  let e : (Bool × Bool × Bool) ≃ Signs :=
    { toFun := fun v => ![v.1, v.2.1, v.2.2]
      invFun := fun s => (s 0, s 1, s 2)
      left_inv := fun _ => rfl
      right_inv := by
        intro s
        funext i
        fin_cases i <;> rfl }
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem sum_pair (i j : Fin 3) :
    (∑ s : Signs, (direction (s i) : ℝ) * direction (s j)) = if i = j then 8 else 0 := by
  rw [sum_signs]
  fin_cases i <;> fin_cases j <;> norm_num [Fintype.sum_bool, direction]

private theorem sum_four (i j : Fin 3) :
    (∑ s : Signs, ((direction (s 0) : ℝ) * direction (s 1)) *
      ((direction (s i) : ℝ) * direction (s j))) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 8 else 0 := by
  rw [sum_signs]
  fin_cases i <;> fin_cases j <;> norm_num [Fintype.sum_bool, direction]

private theorem sum_weight (π : Equiv.Perm (Fin 3)) (w : Signs → ℝ) (B T : Tensor) :
    (∑ s, w s * contraction (cubeMatrix π s * B * (cubeMatrix π s).transpose) T) =
      ∑ i, ∑ j, (∑ s, w s * ((direction (s i) : ℝ) * direction (s j))) *
        (B (π i) (π j) * T i j) := by
  simp only [contraction, cubeMatrix_conjugate, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by simp only [mul_assoc]

private theorem dir_sq (b : Bool) : (direction b : ℝ) * (direction b : ℝ) = 1 := by
  cases b <;> norm_num [direction]

theorem diagonal_sign_sum (π : Equiv.Perm (Fin 3)) (A B T : Tensor) :
    (∑ s : Fin 3 → Bool,
      contraction (polarization .diagonal) (cubeMatrix π s * A * (cubeMatrix π s).transpose) *
        contraction (cubeMatrix π s * B * (cubeMatrix π s).transpose) T) =
    8 * (A (π 0) (π 0) - A (π 1) (π 1)) * ∑ i, B (π i) (π i) * T i i := by
  rw [sum_weight π (fun s => contraction (polarization .diagonal)
    (cubeMatrix π s * A * (cubeMatrix π s).transpose)) B T]
  simp only [contraction_diagonal_polarization, cubeMatrix_conjugate, dir_sq, one_mul]
  simp only [← Finset.mul_sum, sum_pair]
  simp [ite_mul, mul_ite, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem shear_sign_sum (π : Equiv.Perm (Fin 3)) (A B T : Tensor)
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (∑ s : Fin 3 → Bool,
      contraction (polarization .shear) (cubeMatrix π s * A * (cubeMatrix π s).transpose) *
        contraction (cubeMatrix π s * B * (cubeMatrix π s).transpose) T) =
    8 * A (π 0) (π 1) * B (π 0) (π 1) * (T 0 1 + T 1 0) := by
  have h (s : Signs) :
      contraction (polarization .shear) (cubeMatrix π s * A * (cubeMatrix π s).transpose) =
        A (π 0) (π 1) * ((direction (s 0) : ℝ) * direction (s 1)) := by
    rw [contraction_shear_polarization, cubeMatrix_conjugate, cubeMatrix_conjugate,
      hA.apply (π 0) (π 1)]
    ring
  rw [sum_weight π (fun s => contraction (polarization .shear)
    (cubeMatrix π s * A * (cubeMatrix π s).transpose)) B T]
  simp only [h, mul_assoc (A (π 0) (π 1)), ← Finset.mul_sum, sum_four]
  norm_num [Fin.sum_univ_three, hB.apply (π 0) (π 1)]
  ring

end CubicAverage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
