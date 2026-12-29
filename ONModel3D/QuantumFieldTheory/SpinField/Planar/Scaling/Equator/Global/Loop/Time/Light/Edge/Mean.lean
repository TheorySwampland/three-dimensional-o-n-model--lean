module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-! # Matrix compression to the constant vector on a Boolean factor -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

def meanMatrix : Matrix Bool Bool ℂ := Matrix.of fun _ _ => 1/2

theorem mean_compress {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (A × Bool) (A × Bool) ℂ) :
    ∃ N : Matrix A A ℂ, ‖N‖ ≤ ‖M‖ ∧
      ((1 : Matrix A A ℂ) ⊗ₖ meanMatrix) * M * ((1 : Matrix A A ℂ) ⊗ₖ meanMatrix) =
        (N ⊗ₖ (1 : Matrix Bool Bool ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ meanMatrix) := by
  let c : ℂ := (Real.sqrt (1/2) : ℝ)
  have hc : conj c = c := Complex.conj_ofReal _
  have hc₂ : c * c = 1/2 := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (show (0 : ℝ) ≤ 1/2 by norm_num)]
    simp
  let J : Matrix (A × Bool) A ℂ := Matrix.of fun p a => if p.1 = a then c else 0
  have hJH (a : A) (p : A × Bool) :
      Jᴴ a p = if p.1 = a then c else 0 := by
    change conj (if p.1 = a then c else 0) = _
    by_cases h : p.1 = a
    · rw [ite_eq_left h, hc]
    · rw [ite_eq_right h, map_zero]
  have hJJ : Jᴴ * J = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hJH]
    simp [J, ite_mul, mul_ite, Matrix.one_apply]
    split_ifs <;> simp_all
  have hJJ' : J * Jᴴ = (1 : Matrix A A ℂ) ⊗ₖ meanMatrix := by
    ext ⟨a, p⟩ ⟨b, q⟩
    rw [Matrix.mul_apply, Matrix.kronecker_apply]
    simp only [hJH]
    simp [J, ite_mul, Matrix.one_apply, meanMatrix]
    by_cases h : a = b
    · subst b
      simpa using hc₂
    · simp [h]
  let N := Jᴴ * M * J
  have hpush : (N ⊗ₖ (1 : Matrix Bool Bool ℂ)) * J = J * N := by
    ext ⟨a, p⟩ b
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [J, Matrix.of_apply, Matrix.one_apply, ite_mul, mul_ite, mul_comm]
  have hId : ‖(1 : Matrix A A ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hNorm := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [hJJ] at hNorm
  have hJ : ‖J‖ ≤ 1 := by
    apply (mul_self_le_mul_self_iff (norm_nonneg _) zero_le_one).mpr
    rw [← hNorm, one_mul]
    exact hId
  refine ⟨N, ?_, ?_⟩
  · calc
      ‖N‖ ≤ ‖Jᴴ * M‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Jᴴ * M‖ := mul_le_of_le_one_right (norm_nonneg _) hJ
      _ ≤ ‖Jᴴ‖ * ‖M‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M‖ := mul_le_of_le_one_left (norm_nonneg _) ((Matrix.l2_opNorm_conjTranspose _).trans_le hJ)
  · rw [← hJJ', ← Matrix.mul_assoc (N ⊗ₖ (1 : Matrix Bool Bool ℂ)), hpush]
    simp only [N, Matrix.mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
