module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Gram
import Mathlib.Tactic.Ring

/-! An active slab carries a label i and an idle label k. Across
the two inactive time gaps all labels are summed. Reversing both
time ends of the second slab gives a real Gram matrix on the two
ordered active labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

open Matrix Finset
open scoped Kronecker MatrixOrder

variable {I J K O : Type} [Fintype J] [Fintype K] [Fintype O]
    (V : Matrix (I × K) (J × J) ℝ) (U : O → Matrix J J ℝ)

def panel (i : I) (k : K) : Matrix J J ℝ :=
  Matrix.of fun a b => V (i,k) (a,b)

def channel (i j : I) : Matrix (J × J) (J × J) ℝ :=
  ∑ k, panel V i k ⊗ₖ panel V j k

def amplitude : Matrix (I × I) (O × K × O × K) ℝ :=
  Matrix.of fun ij w => (panel V ij.1 w.2.2.2 * U w.2.2.1 * (panel V ij.2 w.2.1)ᵀ * (U w.1)ᵀ).trace

def density := amplitude V U * (amplitude V U)ᵀ

theorem density_nonneg : 0 ≤ density V U := by
  rw [density,← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_self_mul_conjTranspose _).nonneg

theorem density_entry (i j k l : I) :
    density V U (i,j) (k,l) =
      (channel V i k * reflected U * (channel V j l)ᵀ * (reflected U)ᵀ).trace := by
  simp only [density,Matrix.mul_apply,transpose_apply,amplitude,Matrix.of_apply,Fintype.sum_prod_type,
    channel,reflected,transpose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,
    ← kroneckerMap_transpose,← mul_kronecker_mul,trace_kronecker]

omit [Fintype J] in
theorem channel_entry (i j : I) (a b : J × J) :
    channel V i j a b = edge V (a,b) i j := by
  simp only [channel,Matrix.sum_apply,kroneckerMap_apply,panel,Matrix.of_apply,edge]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
end
