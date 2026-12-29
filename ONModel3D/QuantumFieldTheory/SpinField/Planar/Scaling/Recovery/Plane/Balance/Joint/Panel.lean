module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Choi.Positive
public import UniqueCFT.Entropy.SSA.Trace

/-! One open transfer slab with a common active face and a traced idle face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

open UniqueCFT.Entropy (traceRight traceRight_posSemidef trace_mul_kronecker_one)

variable {I K U : Type} [Fintype I] [Fintype K] [Fintype U]
    [DecidableEq I] [DecidableEq K] [DecidableEq U]
    (V : Matrix U (D I × K) ℝ) {M Z : Matrix (D I) (D I) ℝ} {H : Matrix U U ℝ}

/-- The input and output time coordinates precede the unweighted labels. -/
def active (H : Matrix U U ℝ) := traceRight (Vᵀ * H * V)

def beam (M : Matrix (D I) (D I) ℝ) (H : Matrix U U ℝ) :=
  M * reshuffle (active V H) * M

def witness (M Z : Matrix (D I) (D I) ℝ) :=
  V * (reshuffle (M * Z * M) ⊗ₖ (1 : Matrix K K ℝ)) * Vᵀ

omit [DecidableEq I] [DecidableEq K] [DecidableEq U] [Fintype I] in
theorem active_nonneg (hh : 0 ≤ H) : 0 ≤ active V H := by
  unfold active
  rw [← conjTranspose_eq_transpose_of_trivial V]
  exact (traceRight_posSemidef (hh.posSemidef.conjTranspose_mul_mul_same V)).nonneg

omit [DecidableEq K] [DecidableEq U] in
theorem beam_reshuffle (hm : 0 ≤ reshuffle M) (hh : 0 ≤ H) :
    0 ≤ reshuffle (beam V M H) := by
  exact reshuffle_mul (reshuffle_mul hm (by
    rw [reshuffle_reshuffle]
    exact active_nonneg V hh)) hm

omit [DecidableEq U] [Fintype U] in
theorem witness_nonneg (hm : 0 ≤ reshuffle M) (hz : Z ∈ ball I) :
    0 ≤ witness V M Z := by
  have hp := reshuffle_mul (reshuffle_mul hm hz.1) hm
  have hk := hp.posSemidef.kronecker (PosSemidef.one (n := K) (R := ℝ))
  unfold witness
  rw [← conjTranspose_eq_transpose_of_trivial V]
  exact (hk.mul_mul_conjTranspose_same V).nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
