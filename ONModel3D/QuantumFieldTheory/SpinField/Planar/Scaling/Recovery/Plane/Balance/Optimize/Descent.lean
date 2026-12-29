module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Descent.Feasible
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Descent.Feasible
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A real symmetric contraction attains the trace norm of a real
symmetric matrix and gives a feasible logarithmic descent direction. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem symmetric_contraction {S : Matrix I I ℝ} (hS : S.IsHermitian) (hn : ‖S‖ ≤ 1) :
    -(1 : Matrix I I ℝ) ≤ S ∧ S ≤ 1 := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) (star hS.eigenvectorUnitary)
  let d := hS.eigenvalues
  have he : e S = diagonal d := by
    simpa only [e,d,RCLike.ofReal_real_eq_id,Function.id_comp] using
      hS.conjStarAlgAut_star_eigenvectorUnitary
  have hs : ‖e S‖ = ‖S‖ := by
    simp only [e,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  have hd : ‖d‖ ≤ 1 := by rw [← l2_opNorm_diagonal, ← he, hs]; exact hn
  have hi (i : I) : -1 ≤ d i ∧ d i ≤ 1 :=
    abs_le.mp ((pi_norm_le_iff_of_nonneg zero_le_one).mp hd i)
  have he₁ : e (1 : Matrix I I ℝ) = diagonal (fun _ => 1) := by
    simpa only [one_smul] using map_scalar_diagonal e 1
  have he₀ : e (-(1 : Matrix I I ℝ)) = diagonal (fun _ => -1) := by
    simpa only [neg_smul,one_smul] using map_scalar_diagonal e (-1)
  constructor
  · apply (map_le_map_iff e).mp
    rw [he₀,he,diagonal_order]
    exact fun i => (hi i).1
  · apply (map_le_map_iff e).mp
    rw [he,he₁,diagonal_order]
    exact fun i => (hi i).2

theorem witness {A : Matrix I I ℝ} {L : ℝ} (hA : A.IsHermitian) (hL : 0 ≤ L) :
    ∃ B : Matrix I I ℝ, (-L) • (1 : Matrix I I ℝ) ≤ B ∧ B ≤ L • (1 : Matrix I I ℝ) ∧
      (A*B).trace = -(L * Balance.nuclear A) := by
  obtain ⟨X,hX,htrace⟩ := Balance.trace_attain A
  let S := (1/2:ℝ) • (X+Xᵀ)
  have hS : S.IsHermitian := by
    change Sᴴ = S
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [S,transpose_smul,transpose_add,transpose_transpose,add_comm Xᵀ X]
  have hn : ‖S‖ ≤ 1 := by
    have hXt : ‖Xᵀ‖ ≤ 1 := by
      rwa [← conjTranspose_eq_transpose_of_trivial X,l2_opNorm_conjTranspose]
    dsimp only [S]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans
      (by linarith only [hX,hXt])
  have hAt : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  have ht : (A * Xᵀ).trace = (A * X).trace := by
    rw [← trace_transpose (A * Xᵀ),transpose_mul,transpose_transpose,hAt,trace_mul_comm X A]
  have hAS : (A * S).trace = Balance.nuclear A := by
    dsimp only [S]
    rw [Matrix.mul_smul,trace_smul,Matrix.mul_add,trace_add,ht,htrace,smul_eq_mul]
    ring
  obtain ⟨hlo,hhi⟩ := symmetric_contraction hS hn
  refine ⟨L • (-S), ?_,?_,?_⟩
  · rw [neg_smul, ← smul_neg]
    exact matrix_smul_mono (neg_le_neg hhi) hL
  · exact matrix_smul_mono (by simpa only [neg_neg] using neg_le_neg hlo) hL
  · rw [Matrix.mul_smul,Matrix.mul_neg,trace_smul,trace_neg,smul_eq_mul,hAS]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
