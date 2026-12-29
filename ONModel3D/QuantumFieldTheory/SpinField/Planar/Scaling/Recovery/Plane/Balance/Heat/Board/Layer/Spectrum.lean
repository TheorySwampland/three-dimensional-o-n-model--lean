module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Reindex
import UniqueCFT.Entropy.SSA.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Matrix

/-! Transfer the operator norm and heat traces across a Gram
factorization and across a change of layer indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Layer

open Matrix
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
  (norm_le_of_square square_le)
open scoped Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem norm_swap (M : Matrix I J ℝ) : ‖Mᵀ * M‖ = ‖M * Mᵀ‖ := by
  have ht : ‖Mᵀ‖ = ‖M‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose M
  calc
    _ = ‖M‖ * ‖M‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose_mul_self M
    _ = _ := by
      simpa only [conjTranspose_eq_transpose_of_trivial,transpose_transpose,ht] using
        (l2_opNorm_conjTranspose_mul_self Mᵀ).symm

private theorem norm_reindex_le (e : I ≃ J) (A : Matrix I I ℝ) :
    ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  refine norm_le_of_square (Matrix.reindex e e A) (norm_nonneg A) fun x => ?_
  let y : I → ℝ := x ∘ e
  have he (j : J) : (Matrix.reindex e e A *ᵥ x) j = (A *ᵥ y) (e.symm j) := by
    change (∑ k : J, A (e.symm j) (e.symm k) * x k) =
      ∑ k : I, A (e.symm j) k * y k
    exact Fintype.sum_equiv e.symm _ _ fun k => by simp [y]
  calc
    _ = ∑ i, (A *ᵥ y) i ^ 2 := by
      simp only [he]
      exact Equiv.sum_comp e.symm (fun i => (A *ᵥ y) i ^ 2)
    _ ≤ ‖A‖ ^ 2 * ∑ i, y i ^ 2 := square_le A y
    _ = _ := congrArg (‖A‖ ^ 2 * ·) (Equiv.sum_comp e (fun j => x j ^ 2))

theorem norm_reindex (e : I ≃ J) (A : Matrix I I ℝ) : ‖Matrix.reindex e e A‖ = ‖A‖ := by
  refine (norm_reindex_le e A).antisymm ?_
  have he : Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
    ext i j
    simp
  simpa only [he] using norm_reindex_le e.symm (Matrix.reindex e e A)

theorem trace_reindex (e : I ≃ J) (A : Matrix I I ℝ) (m : ℕ) :
    ((Matrix.reindex e e A)^m).trace = (A^m).trace := by
  have hp := map_pow (Matrix.reindexAlgEquiv ℝ ℝ e) A m
  change Matrix.reindex e e (A^m) = (Matrix.reindex e e A)^m at hp
  rw [← hp]
  exact UniqueCFT.Entropy.trace_reindex e (A^m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Layer
end
