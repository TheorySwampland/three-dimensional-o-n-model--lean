module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Dimension-independent control of the transfer trace tail -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Spectrum

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

private theorem geometric_tail {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (m D : ℕ) :
    t ^ m * (1 - t ^ D) ≤ (D : ℝ) / ((m : ℝ) + 1) := by
  have hgap : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hlarge : 1 - t ^ D ≤ (D : ℝ) * (1 - t) := by
    rw [← geom_sum_mul_neg t D]
    refine mul_le_mul_of_nonneg_right ?_ hgap
    calc
      ∑ i ∈ Finset.range D, t ^ i ≤ ∑ _ ∈ Finset.range D, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ ht₀ ht₁
      _ = D := by simp
  have hsmall : ((m : ℝ) + 1) * t ^ m ≤ ∑ i ∈ Finset.range (m + 1), t ^ i := by
    calc
      _ = ∑ _ ∈ Finset.range (m + 1), t ^ m := by
        simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one ht₀ ht₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hweighted : t ^ m * (1 - t) ≤ 1 / ((m : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < (m : ℝ) + 1)).2
    calc
      _ = (((m : ℝ) + 1) * t ^ m) * (1 - t) := by ring
      _ ≤ (∑ i ∈ Finset.range (m + 1), t ^ i) * (1 - t) :=
        mul_le_mul_of_nonneg_right hsmall hgap
      _ = 1 - t ^ (m + 1) := geom_sum_mul_neg t (m + 1)
      _ ≤ 1 := sub_le_self _ (pow_nonneg ht₀ _)
  calc
    t ^ m * (1 - t ^ D) ≤ t ^ m * ((D : ℝ) * (1 - t)) :=
      mul_le_mul_of_nonneg_left hlarge (pow_nonneg ht₀ m)
    _ = (D : ℝ) * (t ^ m * (1 - t)) := by ring
    _ ≤ (D : ℝ) * (1 / ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hweighted (Nat.cast_nonneg _)
    _ = _ := by rw [mul_one_div]

private theorem pow_tail {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {q : ℕ} (hq : 2 ≤ q)
    (D : ℕ) : t ^ q ≤ t ^ (q + D) + (D : ℝ) / ((q : ℝ) - 1) * t ^ 2 := by
  have hden : ((q - 2 : ℕ) : ℝ) + 1 = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq, Nat.cast_ofNat]
    ring
  have h := mul_le_mul_of_nonneg_left (geometric_tail ht₀ ht₁ (q - 2) D) (sq_nonneg t)
  rw [hden, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hq, mul_sub, mul_one, ← pow_add,
    mul_comm (t ^ 2)] at h
  exact sub_le_iff_le_add'.mp h

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A comparison of consecutive transfer traces with a constant controlled
by the normalized second moment of the transfer matrix. -/
theorem trace_tail {A : Matrix I I ℂ} (hA : A.PosSemidef) (hne : A ≠ 0)
    {q : ℕ} (hq : 2 ≤ q) (D : ℕ) :
    ‖A‖ ^ D * (A ^ q).trace.re ≤
      (A ^ (q + D)).trace.re *
        (1 + (D : ℝ) / ((q : ℝ) - 1) * (A ^ 2).trace.re / ‖A‖ ^ 2) := by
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
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hne
  let t (i : I) := eig i / ‖A‖
  have ht₀ (i : I) : 0 ≤ t i := div_nonneg (hA.eigenvalues_nonneg i) hpos.le
  have ht₁ (i : I) : t i ≤ 1 := by
    refine (div_le_one hpos).2 ?_
    exact (Complex.norm_of_nonneg (hA.eigenvalues_nonneg i)).symm.trans_le
      ((norm_le_pi_norm a i).trans_eq hn.symm)
  let S (l : ℕ) := ∑ i, t i ^ l
  have hS (l : ℕ) : S l = (A ^ l).trace.re / ‖A‖ ^ l := by
    simp only [S, t, div_pow, ← Finset.sum_div, ← ht]
  let c := (D : ℝ) / ((q : ℝ) - 1)
  have hc : 0 ≤ c := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (one_le_two.trans hq'))
  have hS₂ : 0 ≤ S 2 := Finset.sum_nonneg fun i _ => sq_nonneg (t i)
  have hS₁ : 1 ≤ S (q + D) := by
    rw [hS, le_div_iff₀ (pow_pos hpos _), one_mul]
    exact trace_pow_lower hA (by omega)
  have hnormalized : S q ≤ S (q + D) * (1 + c * S 2) := by
    calc
      S q ≤ S (q + D) + c * S 2 := by
        simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => pow_tail (ht₀ i) (ht₁ i) hq D
      _ ≤ S (q + D) + (c * S 2) * S (q + D) :=
        add_le_add_right (le_mul_of_one_le_right (mul_nonneg hc hS₂) hS₁) _
      _ = _ := by ring
  calc
    ‖A‖ ^ D * (A ^ q).trace.re = S q * ‖A‖ ^ (q + D) := by
      rw [hS, pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne'), mul_comm]
    _ ≤ S (q + D) * (1 + c * S 2) * ‖A‖ ^ (q + D) :=
      mul_le_mul_of_nonneg_right hnormalized (pow_nonneg hpos.le _)
    _ = _ := by
      rw [mul_right_comm, hS (q + D), div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne'),
        hS 2, ← mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Spectrum
end
