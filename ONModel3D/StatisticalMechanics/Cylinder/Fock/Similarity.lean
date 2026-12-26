module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Diagonal
import Mathlib.Tactic

/-! The same change of basis computes the symmetric tensor trace and the transverse determinant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {A P Q : Matrix I I ℂ} {z : I → ℂ}

theorem trace_diagonal (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : A * P = P * Matrix.diagonal z) (a : Occupation) :
    LinearMap.trace ℂ _ (power a A) = LinearMap.trace ℂ _ (power a (Matrix.diagonal z)) := by
  have he : A = P * Matrix.diagonal z * Q := by
    rw [← hA, mul_assoc, hPQ, mul_one]
  rw [he, power_mul, power_mul, LinearMap.trace_mul_cycle, ← power_mul, hQP,
    power_one, one_mul]

theorem determinant (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : A * P = P * Matrix.diagonal z) (t : ℂ) :
    (1 - t • A).det = ∏ i, (1 - t * z i) := by
  have he : 1 - t • A = P * (1 - t • Matrix.diagonal z) * Q := by
    rw [mul_sub, mul_one, Matrix.mul_smul, ← hA, sub_mul, Matrix.smul_mul, mul_assoc,
      hPQ, mul_one]
  have hd : 1 - t • Matrix.diagonal z = Matrix.diagonal (fun i => 1 - t * z i) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he, Matrix.det_mul_comm, ← mul_assoc, hQP, one_mul, hd, Matrix.det_diagonal]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
