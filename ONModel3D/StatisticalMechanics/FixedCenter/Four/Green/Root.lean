module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Comparison
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The same scalar normalization produces symmetric factors for both
transfer matrices. Their squares are inverse kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V] [NormedRing R] [NormedAlgebra ℝ R]
  {r : ℝ} {T : Matrix V V ℝ} {M P : Matrix V V R}

def root (r : ℝ) (M : Matrix V V R) := (Real.sqrt r)⁻¹ • half M

section Star

variable [StarRing R] [StarModule ℝ R] [ContinuousStar R]

theorem hermitian_half (h : M.IsHermitian) : (half M).IsHermitian := by
  rw [Matrix.IsHermitian, half, Matrix.conjTranspose_tsum]
  exact tsum_congr fun n => by rw [conjTranspose_smul, conjTranspose_pow, h.eq, star_trivial]

theorem hermitian_root (h : M.IsHermitian) (r : ℝ) : (root r M).IsHermitian := by
  rw [Matrix.IsHermitian, root, conjTranspose_smul, (hermitian_half h).eq, star_trivial]

end Star

variable [FiniteDimensional ℝ R]

theorem Dominates.root (h : Dominates T M) (h₁ : ‖(1:R)‖ ≤ 1) (ht : Small T) (r : ℝ) :
    Dominates (root r T) (root r M) :=
  (h.half h₁ ht).smul (inv_nonneg.mpr (Real.sqrt_nonneg _))

omit [FiniteDimensional ℝ R] in
theorem root_square (hr : 0 < r) (M : Matrix V V R) :
    root r M * root r M = r⁻¹ • (half M * half M) := by
  rw [root, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_inv, Real.mul_self_sqrt hr.le]

theorem root_inverse (hr : 0 < r) (hM : Small M) (hp : P = r • (1-M)) :
    root r M * root r M * P = 1 := by
  rw [root_square hr, hp, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hr.ne', hM.inverse]

theorem root_inverse' (hr : 0 < r) (hM : Small M) (hp : P = r • (1-M)) :
    P * (root r M * root r M) = 1 := by
  rw [root_square hr, hp, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ hr.ne', hM.inverse']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
