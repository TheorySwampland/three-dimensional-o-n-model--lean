module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Lower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Partition
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The error bound in diagonal matrix coordinates -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem leftError_apply {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (P : Polynomial ℂ) (N L : ℕ) (M : Matrix I I ℂ) (i j : I) :
    leftError P N L (diagonal (fun i => (a i : ℂ))) M i j =
      ∑ l ∈ Finset.range (N + 1), P.coeff l *
        (((a i : ℂ) ^ (L - l) - (a i : ℂ) ^ L) * M i j * (a j : ℂ) ^ l) := by
  simp only [leftError, Matrix.sum_apply, diagonal_pow, diagonal_sub, mul_diagonal,
    diagonal_mul, Pi.pow_apply, Matrix.smul_apply, smul_eq_mul]

private theorem left_entry (P : Polynomial ℂ) {N L : ℕ} (hN : P.natDegree ≤ N)
    (hNL : N ≤ L) {u v : ℂ} (hu : u ≠ 0) (m : ℂ) :
    ∑ l ∈ Finset.range (N + 1), P.coeff l * ((u ^ (L - l) - u ^ L) * m * v ^ l) =
      u ^ L * m * (P.eval (v / u) - P.eval v) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hN) (v / u),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hN) v,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlL : l ≤ L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hNL
  have hp : u ^ L * (v / u) ^ l = u ^ (L - l) * v ^ l := by
    rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hu)]
    rw [← pow_sub_mul_pow u hlL]
    ring
  calc
    _ = P.coeff l * m * (u ^ (L - l) * v ^ l - u ^ L * v ^ l) := by ring
    _ = _ := by rw [← hp]; ring

/-- Lower spectral rows give power decay, and higher spectral rows give a bound
in terms of the polynomial's real-axis Lipschitz constant. -/
theorem leftError_matrix_bound {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (P : Polynomial ℂ) {N L : ℕ} (hN : P.natDegree ≤ N) (hNL : N ≤ L)
    {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) (4/3), ∀ z ∈ Set.Icc (0 : ℝ) (4/3),
      ‖P.eval (x : ℂ) - P.eval (z : ℂ)‖ ≤ K * |x - z|)
    (M : Matrix I I ℂ) :
    ‖leftError P N L (Matrix.diagonal (fun i => (a i : ℂ))) M‖ ≤
      2 * (3/4 : ℝ) ^ (L - N) * ‖M‖ * (∑ j ∈ Finset.range (N + 1), ‖P.coeff j‖) +
      2 * K * ‖M‖ * (1 / ((L : ℝ) + 1)) := by
  classical
  let S := Finset.univ.filter fun i => a i ≤ 3/4
  let T := Finset.univ.filter fun i => 3/4 < a i
  let Y := leftError P N L (diagonal (fun i => (a i : ℂ))) M
  let lo := Matrix.of fun i j => if i ∈ S then Y i j else 0
  let hi := partitionMatrix a P.eval M L T 1
  have hsplit : Y = lo + hi := by
    ext i j
    change Y i j = lo i j + hi i j
    by_cases hlow : a i ≤ 3/4
    · have hiS : i ∈ S := by simp [S, hlow]
      have hiT : i ∉ T := by simp [T, not_lt_of_ge hlow]
      simp [lo, hi, partitionMatrix, hiS, hiT]
    · have hhigh : 3/4 < a i := lt_of_not_ge hlow
      have hiS : i ∉ S := by simp [S, hlow]
      have hiT : i ∈ T := by simp [T, hhigh]
      have hne : (a i : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr ((by norm_num : (0 : ℝ) < 3/4).trans hhigh).ne'
      simp only [lo, hi, Matrix.of_apply, partitionMatrix,
        ite_eq_right hiS, ite_eq_left hiT, zero_add, div_one, Complex.ofReal_div]
      exact (leftError_apply a P N L M i j).trans (left_entry P hN hNL hne (M i j))
  have hlo : ‖lo‖ ≤
      2 * (3/4 : ℝ) ^ (L - N) * ‖M‖ * ∑ j ∈ Finset.range (N + 1), ‖P.coeff j‖ := by
    simpa only [lo, Y, leftError_apply] using
      lower_bound a P hNL S ha (fun i hi => (Finset.mem_filter.mp hi).2) M
  have hhi : ‖hi‖ ≤ 2 * K * ‖M‖ * (1 / ((L : ℝ) + 1)) := by
    simpa only [hi, one_pow] using partition_bound a ha P.eval hK hP M L T
      (y := 1) zero_le_one (fun i hi => ⟨(Finset.mem_filter.mp hi).2.le, (ha i).2⟩)
  change ‖Y‖ ≤ _
  rw [hsplit]
  exact (norm_add_le lo hi).trans (add_le_add hlo hhi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
