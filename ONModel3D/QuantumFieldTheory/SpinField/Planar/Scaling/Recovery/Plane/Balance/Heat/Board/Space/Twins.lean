module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Power.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Bound

/-! Products of two equal heat kernels, with coordinates labelled
by the two spatial signs. Iteration gives the four parallel strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder

variable {I : Type}

def twins (T : Matrix I I ℝ) : Matrix (Bool → I) (Bool → I) ℝ :=
  Matrix.of fun x y => ∏ s, T (x s) (y s)

private theorem twins_eq (T : Matrix I I ℝ) :
    twins T = (T ⊗ₖ T).submatrix (Equiv.boolArrowEquivProd I) (Equiv.boolArrowEquivProd I) := by
  ext x y
  rw [twins,Matrix.of_apply,Fintype.prod_bool,mul_comm]
  rfl

theorem twins_pos {T : Matrix I I ℝ} (h : T.PosSemidef) : (twins T).PosSemidef := by
  rw [twins_eq]
  exact (h.kronecker h).submatrix _

variable [Fintype I] [DecidableEq I]

theorem twins_pow (T : Matrix I I ℝ) (m : ℕ) : twins T ^ m = twins (T^m) := by
  rw [twins_eq,twins_eq,← Board.tensor_power]
  exact (map_pow (Matrix.reindexAlgEquiv ℝ ℝ (Equiv.boolArrowEquivProd I).symm)
    (T ⊗ₖ T) m).symm

theorem twins_trace (T : Matrix I I ℝ) (m : ℕ) :
    (twins T ^ m).trace = (T^m).trace ^ 2 := by
  rw [twins_eq]
  refine (Layer.trace_reindex (Equiv.boolArrowEquivProd I).symm (T ⊗ₖ T) m).trans ?_
  rw [Board.tensor_power,trace_kronecker,pow_two]

theorem twins_norm {T : Matrix I I ℝ} {ρ : ℝ} (h : ‖T‖ ≤ ρ) :
    ‖twins T‖ ≤ ρ^2 := by
  rw [twins_eq,pow_two]
  exact (Layer.norm_reindex (Equiv.boolArrowEquivProd I).symm (T ⊗ₖ T)).trans_le
    ((Heat.kron_norm T T).trans (mul_le_mul h h (norm_nonneg _) ((norm_nonneg _).trans h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
