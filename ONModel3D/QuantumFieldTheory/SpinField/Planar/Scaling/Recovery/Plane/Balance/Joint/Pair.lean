module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Panel

/-! The Frobenius norm of one weighted panel is attained by a positive marginal test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

open UniqueCFT.Entropy (trace_mul_kronecker_one)

private theorem paired_trace {I : Type} [Fintype I] (X Y : Matrix (D I) (D I) ℝ) :
    ((reshuffle X)ᵀ * reshuffle Y).trace = (Xᵀ*Y).trace := by
  have hs (A B : Matrix (D I) (D I) ℝ) : (Aᵀ*B).trace =
      ∑ p : D I × D I, A p.1 p.2 * B p.1 p.2 := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun p : D I × D I => A p.1 p.2 * B p.1 p.2)).symm
  rw [hs,hs]
  exact (paired I I).sum_comp (fun p => X p.1 p.2 * Y p.1 p.2)

variable {I K U : Type} [Fintype I] [Fintype K] [Fintype U]
    [DecidableEq I] [DecidableEq K] [DecidableEq U]
    (V : Matrix U (D I × K) ℝ) {M Z : Matrix (D I) (D I) ℝ} {H : Matrix U U ℝ}

omit [DecidableEq U] in
theorem witness_trace (hm : 0 ≤ reshuffle M) (hm' : M.IsHermitian)
    (hz : Z ∈ ball I) (H : Matrix U U ℝ) :
    (witness V M Z * H).trace = (Zᵀ * beam V M H).trace := by
  let R := reshuffle (M*Z*M)
  have hr : 0 ≤ R := reshuffle_mul (reshuffle_mul hm hz.1) hm
  have hs : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial R]
    exact hr.posSemidef.isHermitian.eq
  have ht : Mᵀ = M := by
    rw [← conjTranspose_eq_transpose_of_trivial M]
    exact hm'.eq
  have he := paired_trace (M*Z*M) (reshuffle (active V H))
  rw [reshuffle_reshuffle] at he
  change (Rᵀ * active V H).trace = _ at he
  rw [hs,transpose_mul,transpose_mul,ht] at he
  calc
    _ = (active V H * R).trace := by
      unfold witness active
      rw [Matrix.mul_assoc _ Vᵀ H,trace_mul_comm,← Matrix.mul_assoc,trace_mul_kronecker_one]
    _ = _ := by
      rw [trace_mul_comm,he,beam,mul_assoc M,trace_mul_comm M]
      simp only [mul_assoc]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
