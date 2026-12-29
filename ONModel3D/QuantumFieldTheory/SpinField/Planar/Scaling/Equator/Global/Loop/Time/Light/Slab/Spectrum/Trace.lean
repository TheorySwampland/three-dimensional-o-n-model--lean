module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Trace powers of positive finite transfer matrices -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Spectrum

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem re_trace_pow {𝕜 : Type*} [RCLike 𝕜] {A : Matrix I I 𝕜}
    (hA : A.PosSemidef) (m : ℕ) :
    RCLike.re (A ^ m).trace = ∑ i, (hA.isHermitian.eigenvalues i) ^ m := by
  conv_lhs =>
    rw [hA.isHermitian.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, Matrix.trace_diagonal]
  rw [← RCLike.reLm_coe, map_sum]
  simp only [RCLike.reLm_coe, Pi.pow_apply, Function.comp_apply, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private theorem re_trace_power_le {𝕜 : Type*} [RCLike 𝕜] {A : Matrix I I 𝕜}
    (hA : A.PosSemidef) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (RCLike.re (A ^ n).trace) ^ m ≤ (RCLike.re (A ^ m).trace) ^ n := by
  let eig := hA.isHermitian.eigenvalues
  rw [re_trace_pow hA, re_trace_pow hA]
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  let t : ℝ := n / m
  have ht : 1 ≤ t := (one_le_div hmp).2 hmn'
  have hmt : (m : ℝ) * t = n := mul_div_cancel₀ _ hmp.ne'
  have hs : ∑ i, eig i ^ n ≤ (∑ i, eig i ^ m) ^ t := by
    have h := Real.sum_rpow_le_rpow_sum Finset.univ
      (fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) m) ht
    simpa only [← Real.rpow_natCast_mul (hA.eigenvalues_nonneg _), hmt, Real.rpow_natCast] using h
  have hnonneg (k : ℕ) : 0 ≤ ∑ i, eig i ^ k :=
    Finset.sum_nonneg fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) k
  have h := pow_le_pow_left₀ (hnonneg n) hs m
  rwa [← Real.rpow_mul_natCast (hnonneg m), mul_comm t, hmt, Real.rpow_natCast] at h

/-- The unnormalized positive trace power mean is antitone in its exponent. -/
theorem trace_power_le {A : Matrix I I ℂ} (hA : A.PosSemidef)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ((A ^ n).trace.re) ^ m ≤ ((A ^ m).trace.re) ^ n :=
  re_trace_power_le hA hm hmn

/-- The positive trace power mean for a real transfer matrix. -/
theorem real_trace_power_le {A : Matrix I I ℝ} (hA : A.PosSemidef)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (A ^ n).trace ^ m ≤ (A ^ m).trace ^ n :=
  re_trace_power_le hA hm hmn

variable {A : Matrix I I ℂ}

private theorem norm_eq_eigenvalues (hA : A.PosSemidef) :
    ‖A‖ = ‖fun i => (hA.isHermitian.eigenvalues i : ℂ)‖ := by
  conv_lhs =>
    rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rfl

theorem trace_pow_nonneg (hA : A.PosSemidef) (m : ℕ) : 0 ≤ (A ^ m).trace.re := by
  change 0 ≤ RCLike.re (A ^ m).trace
  rw [re_trace_pow hA]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) m

/-- A positive trace power dominates the corresponding power of the operator norm. -/
theorem trace_pow_lower (hA : A.PosSemidef) {m : ℕ} (hm : 0 < m) :
    ‖A‖ ^ m ≤ (A ^ m).trace.re := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  let eig := hA.isHermitian.eigenvalues
  let s := ∑ i, eig i ^ m
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) m
  change ‖A‖ ^ m ≤ RCLike.re (A ^ m).trace
  rw [re_trace_pow hA]
  change ‖A‖ ^ m ≤ s
  rw [← Real.rpow_natCast]
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg A) hs hmp).mp
  rw [norm_eq_eigenvalues hA, pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hs _)]
  intro i
  have hi : 0 ≤ eig i := hA.eigenvalues_nonneg i
  rw [Complex.norm_of_nonneg hi]
  apply (Real.le_rpow_inv_iff_of_pos hi hs hmp).mpr
  rw [Real.rpow_natCast]
  exact Finset.single_le_sum (fun j _ => pow_nonneg (hA.eigenvalues_nonneg j) m) (Finset.mem_univ i)

/-- The dimension times the powered operator norm bounds the trace power. -/
theorem trace_pow_upper (hA : A.PosSemidef) (m : ℕ) :
    (A ^ m).trace.re ≤ (Fintype.card I : ℝ) * ‖A‖ ^ m := by
  change RCLike.re (A ^ m).trace ≤ _
  rw [re_trace_pow hA]
  calc
    _ ≤ ∑ _ : I, ‖A‖ ^ m := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hA.eigenvalues_nonneg i) ?_ m
      rw [norm_eq_eigenvalues hA, ← Complex.norm_of_nonneg (hA.eigenvalues_nonneg i)]
      exact norm_le_pi_norm (fun j => (hA.isHermitian.eigenvalues j : ℂ)) i
    _ = _ := by simp [nsmul_eq_mul]

theorem trace_pow_pos (hA : A.PosSemidef) (hne : A ≠ 0) {m : ℕ} (hm : 0 < m) :
    0 < (A ^ m).trace.re :=
  (pow_pos (norm_pos_iff.mpr hne) m).trans_le (trace_pow_lower hA hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Spectrum
end
