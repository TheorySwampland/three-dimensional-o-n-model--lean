module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Basic.Complex.BigOperators

/-! # Trace bound for an extended transfer interval -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Spectrum

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Extending the transfer interval costs at most the corresponding power of
the operator norm. The bound is uniform in the dimension. -/
theorem trace_pow_add_bound {A : Matrix I I ℂ} (hA : A.PosSemidef) (m k : ℕ) :
    (A ^ (m + k)).trace.re ≤ (A ^ m).trace.re * ‖A‖ ^ k := by
  let eig := hA.isHermitian.eigenvalues
  let a (i : I) := (eig i : ℂ)
  let e := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hA.isHermitian.eigenvectorUnitary
  have he : A = e (diagonal a) := hA.isHermitian.spectral_theorem
  have hn : ‖A‖ = ‖a‖ := by
    rw [he]
    dsimp only [e]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  have ht (l : ℕ) : (A ^ l).trace.re = ∑ i, eig i ^ l := by
    rw [he, ← map_pow, Matrix.diagonal_pow]
    dsimp only [e]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, trace_diagonal]
    simp only [Pi.pow_apply, a, ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [ht, ht, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : 0 ≤ eig i := hA.eigenvalues_nonneg i
  have hle : eig i ≤ ‖A‖ :=
    (Complex.norm_of_nonneg hi).symm.trans_le ((norm_le_pi_norm a i).trans_eq hn.symm)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi hle k) (pow_nonneg hi m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Spectrum
end
