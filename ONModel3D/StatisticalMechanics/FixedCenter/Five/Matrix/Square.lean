module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Diagonal
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! Hilbert–Schmidt control of traces, diagonal weights and products. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

/-- The squared Hilbert–Schmidt norm. -/
def hsSq (M : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem hsSq_nonneg (M : Matrix ι κ ℝ) : 0 ≤ hsSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_hsSq : Continuous (hsSq : Matrix ι κ ℝ → ℝ) := by
  unfold hsSq
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).pow 2

theorem hsSq_smul (M : Matrix ι κ ℝ) (r : ℝ) : hsSq (r • M) = r ^ 2 * hsSq M := by
  simp [hsSq, mul_pow, Finset.mul_sum]

theorem hsSq_transpose (M : Matrix ι κ ℝ) : hsSq Mᵀ = hsSq M := by
  unfold hsSq
  rw [Finset.sum_comm]
  rfl

theorem hsSq_eq_trace (M : Matrix ι κ ℝ) : hsSq M = trace (M * Mᵀ) := by
  simp [hsSq, trace, Matrix.mul_apply, sq]

/-- A Euclidean vector bound controls left multiplication column by column. -/
theorem hsSq_mul_le {M : Matrix ι κ ℝ} {C : ℝ}
    (h : ∀ x, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C * (x ⬝ᵥ x)) (N : Matrix κ η ℝ) :
    hsSq (M * N) ≤ C * hsSq N := by
  rw [← hsSq_transpose, ← hsSq_transpose N, hsSq, hsSq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [dotProduct, Matrix.mulVec, Matrix.col, Matrix.mul_apply,
    transpose_apply, sq] using h (N.col j)

theorem abs_trace_sq_le_hsSq (M : Matrix ι ι ℝ) : |trace (M * M)| ≤ hsSq M := by
  have h : |trace (M * M)| ≤ (hsSq M + hsSq Mᵀ) / 2 := by
    rw [trace, hsSq, hsSq, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [diag_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [transpose_apply]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (M i j + M j i)],
      by linarith [sq_nonneg (M i j - M j i)]⟩
  rw [hsSq_transpose] at h
  linarith

theorem hsSq_le_trace_mul_of_diagonal [DecidableEq ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (ha1 : ∀ i, a i ≤ 1) {N : Matrix ι ι ℝ} (hN : (diagonal a * N).IsSymm) :
    hsSq (diagonal a * N) ≤ trace (diagonal a * N * N) := by
  rw [hsSq, trace]
  apply Finset.sum_le_sum
  intro i _
  rw [diag_apply, Matrix.mul_apply]
  apply Finset.sum_le_sum
  intro j _
  have he : (diagonal a * N) i j = (diagonal a * N) j i := hN.apply j i
  rw [he, diagonal_mul, mul_pow, mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (ha j).le (ha1 j) (by decide))
    (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
