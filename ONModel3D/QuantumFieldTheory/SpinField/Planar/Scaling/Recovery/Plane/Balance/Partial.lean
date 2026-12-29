module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test
public import UniqueCFT.Entropy.SSA.Definition
import UniqueCFT.Entropy.MatrixTraceRestriction

/-! Partial trace preserves positivity and contracts the real nuclear norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I J : Type*}

/-- Partial trace over the second factor, with entries `∑ k, A (i,k) (j,k)`. -/
abbrev sndTrace [Fintype J] (A : Matrix (I × J) (I × J) ℝ) : Matrix I I ℝ :=
  UniqueCFT.Entropy.traceRight A

theorem sndTrace_nonneg [Fintype J] {A : Matrix (I × J) (I × J) ℝ} (h : 0 ≤ A) :
    0 ≤ sndTrace A :=
  (UniqueCFT.Entropy.traceRight_posSemidef h.posSemidef).nonneg

theorem trace_sndTrace [Fintype I] [Fintype J] (A : Matrix (I × J) (I × J) ℝ) :
    (sndTrace A).trace = A.trace :=
  UniqueCFT.Entropy.trace_traceRight A

theorem sndTrace_nuclear [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix (I × J) (I × J) ℝ) : nuclear (sndTrace A) ≤ nuclear A := by
  obtain ⟨B,hB,htrace⟩ := trace_attain (sndTrace A)
  have hLift : ‖B ⊗ₖ (1 : Matrix J J ℝ)‖ ≤ 1 := by
    simpa only [Equiv.refl_symm,Matrix.reindex_refl_refl] using
      (UniqueCFT.Entropy.Mutual.norm_lift_le (Equiv.refl (I × J)) B).trans hB
  rw [← htrace,sndTrace,← UniqueCFT.Entropy.trace_mul_kronecker_one]
  exact (le_abs_self _).trans (trace_test A _ hLift)

theorem sndTrace_reflected [Fintype I] [Fintype J] (X : J → Matrix I I ℝ) :
    sndTrace (reflected X) = marginal X := by
  ext i j
  simp only [sndTrace,UniqueCFT.Entropy.traceRight_apply,reflected,marginal,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,kronecker_apply,Matrix.trace,Matrix.diag_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum,mul_comm]

theorem marginal_nonneg [Fintype I] [Fintype J] (X : J → Matrix I I ℝ) (hX : 0 ≤ reflected X) :
    0 ≤ marginal X := by
  rw [← sndTrace_reflected]
  exact sndTrace_nonneg hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
