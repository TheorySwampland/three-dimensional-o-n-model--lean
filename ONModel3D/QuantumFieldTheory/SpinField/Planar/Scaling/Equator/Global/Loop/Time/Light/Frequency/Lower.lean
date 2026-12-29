module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NormNum

/-! # Moving a power past a matrix on the lower spectral range -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Matrix
open scoped Matrix.Norms.L2Operator

/-- On rows with spectrum at most (3/4), the error made by moving the outer power
is bounded by diagonal decay and the coefficient sum. -/
theorem lower_bound {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (P : Polynomial ℂ) {N L : ℕ} (hNL : N ≤ L) (S : Finset I)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hS : ∀ i ∈ S, a i ≤ 3/4) (M : Matrix I I ℂ) :
    ‖Matrix.of (fun i j => if i ∈ S then
      ∑ l ∈ Finset.range (N + 1), P.coeff l *
        (((a i : ℂ) ^ (L - l) - (a i : ℂ) ^ L) * M i j * (a j : ℂ) ^ l)
      else 0)‖ ≤
      2 * (3/4 : ℝ) ^ (L - N) * ‖M‖ * ∑ l ∈ Finset.range (N + 1), ‖P.coeff l‖ := by
  let b := 2 * (3/4 : ℝ) ^ (L - N)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let D (l : ℕ) : Matrix I I ℂ := diagonal fun i =>
    if i ∈ S then (a i : ℂ) ^ (L - l) - (a i : ℂ) ^ L else 0
  let R (l : ℕ) : Matrix I I ℂ := diagonal fun i => (a i : ℂ) ^ l
  have hD (l : ℕ) (hl : l ≤ N) : ‖D l‖ ≤ b := by
    dsimp only [D]
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hb]
    intro i
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      have hp (n : ℕ) (hn : L - N ≤ n) : ‖(a i : ℂ) ^ n‖ ≤ (3/4 : ℝ) ^ (L - N) := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha i).1]
        exact (pow_le_pow_left₀ (ha i).1 (hS i hi) n).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
      exact (norm_sub_le _ _).trans
        ((add_le_add (hp (L - l) (by omega)) (hp L (Nat.sub_le ..))).trans_eq (two_mul _).symm)
    · simpa only [ite_eq_right hi, norm_zero] using hb
  have hR (l : ℕ) : ‖R l‖ ≤ 1 := by
    dsimp only [R]
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha i).1]
    exact pow_le_one₀ (ha i).1 (ha i).2
  let T (l : ℕ) : Matrix I I ℂ := P.coeff l • (D l * M * R l)
  have hentry : Matrix.of (fun i j => if i ∈ S then
      ∑ l ∈ Finset.range (N + 1), P.coeff l *
        (((a i : ℂ) ^ (L - l) - (a i : ℂ) ^ L) * M i j * (a j : ℂ) ^ l)
      else 0) = ∑ l ∈ Finset.range (N + 1), T l := by
    ext i j
    by_cases hi : i ∈ S <;>
      simp [T, D, R, hi, Matrix.of_apply, Matrix.sum_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.smul_apply, smul_eq_mul]
  have hT (l : ℕ) (hl : l ∈ Finset.range (N + 1)) : ‖T l‖ ≤ b * ‖M‖ * ‖P.coeff l‖ := by
    have hDM : ‖D l * M‖ ≤ b * ‖M‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (hD l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (norm_nonneg _))
    have hDMR : ‖D l * M * R l‖ ≤ b * ‖M‖ :=
      (l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hR l)).trans hDM)
    calc
      ‖T l‖ = ‖P.coeff l‖ * ‖D l * M * R l‖ := norm_smul _ _
      _ ≤ ‖P.coeff l‖ * (b * ‖M‖) := mul_le_mul_of_nonneg_left hDMR (norm_nonneg _)
      _ = b * ‖M‖ * ‖P.coeff l‖ := mul_comm _ _
  rw [hentry]
  exact (norm_sum_le (E := Matrix I I ℂ) _ _).trans ((Finset.sum_le_sum hT).trans_eq (Finset.mul_sum ..).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
