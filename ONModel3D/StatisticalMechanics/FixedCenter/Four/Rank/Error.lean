module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Near

/-! The error term of center/pair.md (4). In an eigenbasis of K
the low columns are paid by their squared eigenvalues and the high columns
by their eigenvalues times the squared norm of the remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

namespace Split

variable {hK : K.PosSemidef} {M : ℝ} (P Q : Split hK M)

theorem rest_root (P : Split hK M) : P.restᵀ * root hK = P.filter * K := by
  rw [rest, transpose_mul, transpose_transpose, Matrix.mul_assoc, root_gram]

theorem rest_mass (P : Split hK M) (hM : 0 ≤ M) (S : ℝ) :
    mass (P.restᵀ * root hK) ≤ loss hK S M := by
  rw [mass_basis hK.isHermitian, loss, mass_lower, trace_upper, indices, Finset.sum_filter,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : energy (root hK *ᵥ eigenvector hK.isHermitian i) = hK.isHermitian.eigenvalues i := by
    rw [root_energy, mulVec_eigenvector, dotProduct_smul, eigenvector_dot, ite_eq_left rfl,
      smul_eq_mul, mul_one]
  split_ifs
  · rw [mul_zero, zero_add, ← mulVec_mulVec]
    exact (P.small.transpose (mul_nonneg zero_le_two hM) _).trans_eq (by rw [he])
  · rw [mul_zero, add_zero, P.rest_root, ← mulVec_mulVec, mulVec_eigenvector]
    exact (P.op _).trans_eq (by rw [energy_smul, energy_eigenvector, mul_one])

def error := P.restᵀ * root hK + (root hK)ᵀ * Q.rest - P.restᵀ * Q.rest

theorem gram_add_error : P.mainᵀ * Q.main + P.error Q = K := by
  rw [main, main, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, error, root_gram]
  abel

theorem error_mass (hM : 0 ≤ M) (S : ℝ) : mass (P.error Q) ≤ 18 * loss hK S M := by
  let X := P.restᵀ * root hK
  let Y := (root hK)ᵀ * Q.rest
  let Z := P.restᵀ * Q.rest
  have hX : mass X ≤ loss hK S M := P.rest_mass hM S
  have hY : mass Y ≤ loss hK S M := by
    rw [← mass_transpose, show Y = _ from rfl, transpose_mul, transpose_transpose]
    exact Q.rest_mass hM S
  have hZ : mass Z ≤ 4 * loss hK S M := by
    unfold Z rest
    rw [← Matrix.mul_assoc]
    exact (Q.op.mass_right _).trans (mul_le_mul_of_nonneg_left hX (by norm_num))
  have h : mass (P.error Q) ≤ 3 * (mass X + mass Y + mass Z) := by
    simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    change (X i j + Y i j - Z i j)^2 ≤ _
    nlinarith only [sq_nonneg (X i j - Y i j), sq_nonneg (X i j + Z i j),
      sq_nonneg (Y i j + Z i j)]
  linarith only [h, hX, hY, hZ]

theorem entry_le {i j : T} {v w : ℝ} (hi : P.column i ≤ 4 * v) (hj : Q.column j ≤ 4 * w) :
    K i j ≤ 4 * √(v * w) + P.error Q i j := by
  have hv : 0 ≤ v := by linarith only [hi, P.column_nonneg i]
  have hw : 0 ≤ w := by linarith only [hj, Q.column_nonneg j]
  have hs := (dot_sq_le (P.main.col i) (Q.main.col j)).trans
    (mul_le_mul hi hj (Q.column_nonneg j) (mul_nonneg (by norm_num) hv))
  have he : (4 * √(v * w))^2 = (4 * v) * (4 * w) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hv hw)]
    ring
  have hk : K i j = P.main.col i ⬝ᵥ Q.main.col j + P.error Q i j :=
    congrArg (fun A : Matrix T T ℝ => A i j) (P.gram_add_error Q).symm
  rw [hk]
  exact add_le_add_left (le_of_sq_le_sq (hs.trans_eq he.symm) (by positivity)) _

theorem entry_square_le {i j : T} {v w : ℝ} (hi : P.column i ≤ 4 * v)
    (hj : Q.column j ≤ 4 * w) :
    max (K i j - 4 * √(v * w)) 0 ^ 2 ≤ (P.error Q i j)^2 := by
  have hh := P.entry_le Q hi hj
  have hm : max (K i j - 4 * √(v * w)) 0 ≤ |P.error Q i j| :=
    max_le ((by linarith only [hh] : K i j - 4 * √(v * w) ≤ P.error Q i j).trans
      (le_abs_self _)) (abs_nonneg _)
  exact (pow_le_pow_left₀ (le_max_right _ _) hm 2).trans_eq (sq_abs _)

end Split

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
