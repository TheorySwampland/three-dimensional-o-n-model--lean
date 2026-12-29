module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fidelity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In a real eigenbasis of the difference of the two positive square
roots, the ordinary diagonal entries of the difference of their squares
control the squared eigenvalues. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix Finset
open scoped MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem square_distance_diagonal {P Q : Matrix I I ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    ∃ U : Matrix I I ℝ, U * Uᵀ = 1 ∧
      ((CFC.sqrt P - CFC.sqrt Q) * (CFC.sqrt P - CFC.sqrt Q)).trace ≤
        ∑ i, |(Uᵀ * (P-Q) * U) i i| := by
  let A := CFC.sqrt P
  let B := CFC.sqrt Q
  let D := A-B
  have hA : A.PosSemidef := (CFC.sqrt_nonneg P).posSemidef
  have hB : B.PosSemidef := (CFC.sqrt_nonneg Q).posSemidef
  have hD : D.IsHermitian := hA.isHermitian.sub hB.isHermitian
  let U : Matrix I I ℝ := hD.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) (star hD.eigenvectorUnitary)
  let d := hD.eigenvalues
  have hU : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial U,← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have he (M : Matrix I I ℝ) : e M = Uᵀ * M * U := by
    simp only [e,U,Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  have heD : e D = diagonal d := by
    simpa only [e,d,RCLike.ofReal_real_eq_id,Function.id_comp] using
      hD.conjStarAlgAut_star_eigenvectorUnitary
  have htrace (M : Matrix I I ℝ) : (e M).trace = M.trace := by
    rw [he,trace_mul_cycle,hU,Matrix.one_mul]
  have hA' : 0 ≤ e A := by
    simpa only [map_zero] using (map_le_map_iff e).mpr hA.nonneg
  have hB' : 0 ≤ e B := by
    simpa only [map_zero] using (map_le_map_iff e).mpr hB.nonneg
  have hsqA : A*A = P := CFC.sqrt_mul_sqrt_self P hp
  have hsqB : B*B = Q := CFC.sqrt_mul_sqrt_self Q hq
  have hprod : P-Q = A*D + D*B := by
    change P-Q = A*(A-B) + (A-B)*B
    rw [mul_sub,sub_mul,sub_add_sub_cancel,hsqA,hsqB]
  have hdiff (i : I) : d i = (e A) i i - (e B) i i := by
    have hd := congrArg (fun M : Matrix I I ℝ => M i i) heD
    change e (A-B) i i = (diagonal d) i i at hd
    rw [map_sub,Matrix.sub_apply,diagonal_apply_eq] at hd
    exact hd.symm
  have hdiag (i : I) : (e (P-Q)) i i = d i * ((e A) i i + (e B) i i) := by
    rw [hprod,map_add,map_mul,map_mul,heD,Matrix.add_apply,mul_diagonal,diagonal_mul]
    ring
  refine ⟨U,hU,?_⟩
  change (D*D).trace ≤ ∑ i, |(Uᵀ * (P-Q) * U) i i|
  rw [← htrace (D*D),map_mul,heD,diagonal_mul_diagonal,trace_diagonal]
  refine sum_le_sum fun i _ => ?_
  have hai := hA'.posSemidef.diag_nonneg (i := i)
  have hbi := hB'.posSemidef.diag_nonneg (i := i)
  have hd : |d i| ≤ (e A) i i + (e B) i i := by
    rw [hdiff,abs_le]
    constructor <;> linarith
  rw [← he,hdiag,abs_mul,abs_of_nonneg (add_nonneg hai hbi)]
  change d i * d i ≤ _
  rw [← sq,← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
