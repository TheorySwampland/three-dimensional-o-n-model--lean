module

public import UniqueCFT.Entropy.SSA.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! Real spectral data and power traces for positive board transfers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

open Matrix
open UniqueCFT.Entropy.SSA (Resolution)
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- A real orthogonal resolution with eigenvalues bounded by the operator norm. -/
theorem real_spectrum (hA : A.PosSemidef) : ∃ d : Resolution A, ∀ i, d.val i ≤ ‖A‖ := by
  have hn : ‖A‖ = ‖hA.isHermitian.eigenvalues‖ := by
    conv_lhs =>
      rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
        CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
        RCLike.ofReal_real_eq_id, Function.id_comp]
  refine ⟨Resolution.spectral hA, fun i => ?_⟩
  change hA.isHermitian.eigenvalues i ≤ ‖A‖
  rw [hn, ← Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
  exact norm_le_pi_norm hA.isHermitian.eigenvalues i

/-- The power trace counts the eigenvalues of any real orthogonal resolution. -/
theorem trace_power (d : Resolution A) (m : ℕ) : ∑ i, d.val i ^ m = (A ^ m).trace := by
  let U : unitary (Matrix I I ℝ) := ⟨d.U, by
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact ⟨d.left, d.right⟩⟩
  have hA : (Unitary.conjStarAlgAut ℝ _ U) (diagonal d.val) = A := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, U] using d.factor.symm
  conv_rhs =>
    rw [← hA, ← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp only [Pi.pow_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
end
