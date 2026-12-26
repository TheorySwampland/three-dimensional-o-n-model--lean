module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Test
import Mathlib.Tactic

/-! Applying a contraction after subtracting the rolling block average.
The resulting rows have squared norm at most four, as does the operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
variable {k R : ℕ} {Ω : Type} [TopologicalSpace Ω] {Q : I → DyadicTorus k → ℝ}

theorem test_form (K : Matrix T T ℝ) (Q : I → T → ℝ) :
    test K Q = ∑ i, Q i ⬝ᵥ K *ᵥ Q i := by
  simp only [test, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

def rows (R : ℕ) (Q : I → DyadicTorus k → ℝ) (i : I) (x : DyadicTorus k) :=
  ∑ y, Q i y * Record.defect R y x

omit [Fintype I] in
theorem rows_mul (R : ℕ) (Q : I → DyadicTorus k → ℝ) (v : DyadicTorus k → ℝ) (i : I) :
    ∑ x, rows R Q i x * v x =
      ∑ y, Q i y * (v y - Domination.block R v y) := by
  simp only [rows, Finset.sum_mul, ← Record.sum_defect (R := R) v, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem Contract.rows_square (hQ : Contract Q) (hR : 0 < R) (i : I) :
    ∑ x, rows R Q i x ^ 2 ≤ 4 :=
  (Record.defect_norm_le hR (Q i)).trans
    ((mul_le_mul_of_nonneg_left (hQ.row i) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (mul_one _))

theorem Contract.rows_norm (hQ : Contract Q) (hR : 0 < R) (v : DyadicTorus k → ℝ) :
    (∑ i, (∑ x, rows R Q i x * v x)^2) ≤ 4 * ∑ x, v x ^ 2 := by
  refine le_trans ?_ ((hQ.norm ((difference R).mulVec v)).trans (difference_norm hR v))
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  rw [rows_mul]
  exact Finset.sum_congr rfl fun y _ => congrArg (Q i y * ·) (Record.sum_defect v y).symm

theorem test_high (R : ℕ) (K : Matrix (DyadicTorus k) (DyadicTorus k) ℝ)
    (Q : I → DyadicTorus k → ℝ) :
    test (high R K) Q = test K (rows R Q) := by
  rw [test_form, test_form]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [high, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rfl

theorem test_gram (E : Expectation Ω) {W : T → Ω → ℝ} (hW : ∀ x, Continuous (W x))
    (Q : I → T → ℝ) :
    test (gram E W) Q = ∑ i, E (fun ω => (∑ x, Q i x * W x ω)^2) := by
  simp only [test_form, gram_form E hW]

theorem high_square (R : ℕ) (E : Expectation Ω) {W : DyadicTorus k → Ω → ℝ}
    (hW : ∀ x, Continuous (W x)) (Q : I → DyadicTorus k → ℝ) :
    test (high R (gram E W)) Q =
      ∑ i, E (fun ω => (∑ x, rows R Q i x * W x ω)^2) := by
  rw [test_high, test_gram E hW]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
