module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Compare positive trace moments with powers of the matrix operator norm -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem positive_trace_bounds {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    ‖A‖ ≤ A.trace.re ∧ A.trace.re ≤ (Fintype.card I : ℝ) * ‖A‖ := by
  let eig i := hA.isHermitian.eigenvalues i
  let a (i : I) := (eig i : ℂ)
  have ha (i : I) : 0 ≤ eig i := hA.eigenvalues_nonneg i
  have hnorm : ‖A‖ = ‖a‖ := by
    conv_lhs =>
      rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
        CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    rfl
  have ht : A.trace.re = ∑ i, eig i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rfl
  have hc (i : I) : ‖a i‖ = eig i := Complex.norm_of_nonneg (ha i)
  rw [ht, hnorm]
  constructor
  · rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => ha i)]
    intro i
    rw [hc]
    exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  · calc
      _ ≤ ∑ _ : I, ‖a‖ := Finset.sum_le_sum fun i _ =>
        (hc i).symm.trans_le (norm_le_pi_norm a i)
      _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 900000 in
/-- The trace of a power of a Gram matrix bounds the same power of its
operator norm, up to the dimension of its domain. -/
theorem gram_trace_bounds (A : Matrix I I ℂ) (k : ℕ) :
    (‖A‖^2)^(2^k) ≤ ((Aᴴ * A)^(2^k)).trace.re ∧
      ((Aᴴ * A)^(2^k)).trace.re ≤ (Fintype.card I : ℝ) * (‖A‖^2)^(2^k) := by
  have hself : IsSelfAdjoint (Aᴴ * A) := IsSelfAdjoint.star_mul_self A
  have hpos : ((Aᴴ * A)^(2^k)).PosSemidef := by
    cases k with
    | zero => simpa only [pow_zero, pow_one] using posSemidef_conjTranspose_mul_self A
    | succ k =>
      rw [show (2 : ℕ)^(k+1) = 2^k * 2 from pow_succ 2 k, pow_mul, pow_two]
      let R : Matrix I I ℂ := (Aᴴ * A)^(2^k)
      change (R * R).PosSemidef
      have hR : Rᴴ = R := (hself.pow _).star_eq
      have hRR : (Rᴴ * R).PosSemidef := posSemidef_conjTranspose_mul_self R
      rw [hR] at hRR
      exact hRR
  have hn : ‖(Aᴴ * A)^(2^k)‖ = (‖A‖^2)^(2^k) := by
    rw [hself.norm_pow_two_pow, l2_opNorm_conjTranspose_mul_self, pow_two]
  simpa only [hn] using positive_trace_bounds hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
