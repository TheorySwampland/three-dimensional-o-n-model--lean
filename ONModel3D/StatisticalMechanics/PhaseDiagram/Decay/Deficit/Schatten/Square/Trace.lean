module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Traces of products of real matrices for the square function of positive/dominance.md:
the inequality of Cauchy and Schwarz, positivity, and the expansion of the fourth power
of a sum of two symmetric matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {m n : Type} [Fintype m] [Fintype n]

theorem trace_transpose_mul_eq (X Y : Matrix m n ℝ) :
    trace (Xᵀ * Y) = ∑ z : n × m, X z.2 z.1 * Y z.2 z.1 := by
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]

theorem trace_transpose_mul_self_nonneg (X : Matrix m n ℝ) : 0 ≤ trace (Xᵀ * X) := by
  rw [trace_transpose_mul_eq]
  exact sum_nonneg fun z _ => mul_self_nonneg _

/-- The inequality of Cauchy and Schwarz for the trace. -/
theorem trace_transpose_mul_sq_le (X Y : Matrix m n ℝ) :
    trace (Xᵀ * Y) ^ 2 ≤ trace (Xᵀ * X) * trace (Yᵀ * Y) := by
  simp only [trace_transpose_mul_eq, ← sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

open scoped MatrixOrder in
/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_posSemidef_mul_nonneg {P Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ trace (P * Q) := by
  classical
  obtain ⟨R,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (hP.mul_mul_conjTranspose_same R).trace_nonneg

theorem posSemidef_mul_self {H : Matrix n n ℝ} (hH : Hᵀ = H) : (H * H).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self H
  rwa [conjTranspose_eq_transpose_of_trivial, hH] at h

/-- The trace of the fourth power. -/
def quartic (H : Matrix n n ℝ) : ℝ := trace (H * H * (H * H))

theorem quartic_nonneg {H : Matrix n n ℝ} (hH : Hᵀ = H) : 0 ≤ quartic H :=
  trace_posSemidef_mul_nonneg (posSemidef_mul_self hH) (posSemidef_mul_self hH)

private theorem rotate (A B C D : Matrix n n ℝ) :
    trace (A * (B * (C * D))) = trace (B * (C * (D * A))) := by
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The mixed terms of the fourth power are bounded by two of them. -/
theorem quartic_add {H D : Matrix n n ℝ} (hH : Hᵀ = H) (hD : Dᵀ = D) :
    |quartic (H + D) - quartic H - 4 * trace (H * H * (H * D))| ≤
      8 * trace (H * H * (D * D)) + 3 * quartic D := by
  have hP := posSemidef_mul_self hH
  have hQ := posSemidef_mul_self hD
  have ha := trace_posSemidef_mul_nonneg hP hQ
  have hb := quartic_nonneg hD
  have h1 := trace_transpose_mul_sq_le (D * H) (H * D)
  have h2 := trace_transpose_mul_sq_le (D * H) (D * D)
  simp only [transpose_mul, hH, hD, quartic, Matrix.mul_assoc] at h1 h2 ha hb ⊢
  rw [rotate D H H D, ← rotate H H D D] at h1
  rw [← rotate H H D D] at h2
  have h3 : |trace (H * (D * (H * D)))| ≤ trace (H * (H * (D * D))) :=
    abs_le_of_sq_le_sq (by rwa [sq (trace (H * (H * (D * D))))]) ha
  have h4 : 2 * |trace (H * (D * (D * D)))| ≤
      trace (H * (H * (D * D))) + trace (D * (D * (D * D))) := by
    have h5 := sq_abs (trace (H * (D * (D * D))))
    refine le_of_sq_le_sq ?_ (add_nonneg ha hb)
    nlinarith [sq_nonneg (trace (H * (H * (D * D))) - trace (D * (D * (D * D))))]
  have h5 : trace ((H + D) * ((H + D) * ((H + D) * (H + D)))) - trace (H * (H * (H * H))) -
      4 * trace (H * (H * (H * D))) = 4 * trace (H * (H * (D * D))) +
        2 * trace (H * (D * (H * D))) + 4 * trace (H * (D * (D * D))) +
        trace (D * (D * (D * D))) := by
    simp only [Matrix.add_mul, Matrix.mul_add, trace_add]
    linear_combination 3 * rotate D H H H + 2 * rotate H D H H + rotate H H D H +
      3 * rotate D H H D + 2 * rotate D D H H + rotate H D D H + rotate D H D H +
      3 * rotate D H D D + 2 * rotate D D H D + rotate D D D H
  rw [h5]
  rw [abs_le] at h3 ⊢
  have h6 := abs_le.1 (show |trace (H * (D * (D * D)))| ≤
    (trace (H * (H * (D * D))) + trace (D * (D * (D * D)))) / 2 by linarith)
  constructor <;> linarith [h3.1, h3.2, h6.1, h6.2]

theorem trace_cube_sq_le {H D : Matrix n n ℝ} (hH : Hᵀ = H) (hD : Dᵀ = D) :
    trace (H * H * (H * D)) ^ 2 ≤ quartic H * trace (H * H * (D * D)) := by
  have h1 := trace_transpose_mul_sq_le (H * H) (H * D)
  simp only [transpose_mul, hH, hD, quartic, Matrix.mul_assoc] at h1 ⊢
  rwa [rotate D H H D] at h1

theorem trace_square_sq_le {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) :
    trace (P * Q) ^ 2 ≤ trace (P * P) * trace (Q * Q) := by
  have h1 := trace_transpose_mul_sq_le P Q
  rwa [hP, hQ] at h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
