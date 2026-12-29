module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Modulus
import Mathlib.Tactic.Ring

/-! Sum the positive tensor caps over all terms of a finite end expansion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix Finset
open scoped Kronecker MatrixOrder

theorem major {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (E : J → Matrix I I ℝ) (a : J → ℝ) (z : Matrix J J ℝ)
    (hz : ∀ i j, |z i j| ≤ 1) {R : Matrix (I × I) (I × I) ℝ} (hr : 0 ≤ R)
    (he : R = ∑ i, ∑ j, ((a i * a j)^2 * z i j) • (E i ⊗ₖ E j)) :
    R ≤ ∑ i, ∑ j, (2 * a i * a j)^2 • (cap (E i) ⊗ₖ cap (E j)) := by
  have hsym : R + Rᵀ = ∑ i, ∑ j, (a i * a j)^2 •
      (z i j • ((E i ⊗ₖ E j) + (E i ⊗ₖ E j)ᵀ)) := by
    simp only [he,transpose_sum,transpose_smul,← Finset.sum_add_distrib,smul_add,smul_smul]
  have hterm (i j : J) :
      (a i * a j)^2 • (z i j • ((E i ⊗ₖ E j) + (E i ⊗ₖ E j)ᵀ)) ≤
        (2 * a i * a j)^2 • (cap (E i) ⊗ₖ cap (E j)) := by
    have hb := term (E i) (E j) (hz i j)
    have hs :
        (a i * a j)^2 • (z i j • ((E i ⊗ₖ E j) + (E i ⊗ₖ E j)ᵀ)) ≤
          (a i * a j)^2 • ((4:ℝ) • (cap (E i) ⊗ₖ cap (E j))) := by
      apply Matrix.le_iff.mpr
      rw [← smul_sub]
      exact (Matrix.le_iff.mp hb).smul (sq_nonneg _)
    refine hs.trans_eq ?_
    rw [smul_smul]
    congr 1
    ring
  calc
    R ≤ R + Rᵀ := le_add_of_nonneg_right hr.posSemidef.transpose.nonneg
    _ = _ := hsym
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
