module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Conservation
import Mathlib.Tactic.Ring

/-! Coordinate bounds from a tilted frame give a bound on
the original tensor by orthogonal conjugation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Matrix QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)

private theorem conjugate_apply (O T : Stress.Tensor) (i j : Fin 3) :
    (O * T * O.transpose) i j = ∑ a, ∑ b, O i a * O j b * T a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem abs_orthogonal_entry {O : Stress.Tensor} (hO : O.transpose * O = 1) (a i : Fin 3) :
    |O a i| ≤ 1 := by
  have he : (∑ b, (O b i)^2) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
      congrFun (congrFun hO i) i
  have hh : (O a i)^2 ≤ 1 := by
    rw [← he]
    exact Finset.single_le_sum (fun b _ => sq_nonneg (O b i)) (Finset.mem_univ a)
  exact le_of_sq_le_sq (by simpa only [sq_abs, one_pow] using hh) zero_le_one

theorem PairLaw.recover_bound {F : Entries} {r C : ℝ} (L : PairLaw F r) {x : Point 2}
    (hx : x ≠ 0) (hp : x ≠ axisPoint r) (O : Stress.Tensor) (hO : O.transpose * O = 1)
    (t : ℝ) (hC : 0 ≤ C)
    (h : ∀ i j, |F 2 (fun _ => 0) (fun k => O.mulVec (![0,axisPoint r] k-x) + axisPoint (-t))
      i j (axisPoint (-t))| ≤ C) :
    ∀ i j, |pairTensor F r i j x| ≤ 9*C := by
  let T : Stress.Tensor := fun i j => pairTensor F r i j x
  let U : Stress.Tensor := fun i j => F 2 (fun _ => 0)
    (fun k => O.mulVec (![0,axisPoint r] k-x) + axisPoint (-t)) i j (axisPoint (-t))
  have hconj : U = O * T * O.transpose := by
    ext i j
    rw [conjugate_apply]
    simpa only [sub_self, Matrix.mulVec_zero, zero_add] using
      L.turns O hO x (axisPoint (-t)) x hx hp i j
  have hinv : O.transpose * U * O = T := by
    rw [hconj, ← Matrix.mul_assoc O.transpose (O*T) O.transpose,
      ← Matrix.mul_assoc O.transpose O T, hO, Matrix.one_mul,
      Matrix.mul_assoc T O.transpose O, hO, Matrix.mul_one]
  intro i j
  have he : T i j = ∑ a, ∑ b, O a i * O b j * U a b := by
    calc
      _ = (O.transpose * U * O) i j := congrFun (congrFun hinv.symm i) j
      _ = _ := by
        simpa only [Matrix.transpose_transpose, Matrix.transpose_apply] using
          conjugate_apply O.transpose U i j
  change |T i j| ≤ 9*C
  rw [he]
  calc
    _ ≤ ∑ a, ∑ b, |O a i * O b j * U a b| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, C := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hprod : |O a i| * |O b j| ≤ 1 := by
        simpa only [one_mul] using
          mul_le_mul (abs_orthogonal_entry hO a i) (abs_orthogonal_entry hO b j)
            (abs_nonneg _) zero_le_one
      rw [abs_mul, abs_mul, ← one_mul C]
      exact (mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right hprod hC)
    _ = _ := by simp; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
