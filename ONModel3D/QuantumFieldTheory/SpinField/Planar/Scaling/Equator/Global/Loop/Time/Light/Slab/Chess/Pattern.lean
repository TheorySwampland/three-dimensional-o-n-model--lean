module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Pattern.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Trace
import Mathlib.Analysis.Matrix.PosDef

/-! # From one marked cell to its reflected copies -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess.Chain

open Matrix
open scoped ComplexOrder

variable {I J : Type*} [Fintype J]

private theorem norm_trace_of_posSemidef {A : Matrix J J ℂ} (hA : A.PosSemidef) :
    ‖A.trace‖ = A.trace.re := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (Complex.norm_of_nonneg' hA.trace_nonneg)

variable [Fintype I] [DecidableEq J] (D : Chain I J)

/-- At a dyadic number of pairs, one marked cell is bounded by its full reflected tiling
and the unmarked partition. -/
theorem disseminate (j : ℕ) (f : I → ℂ) :
    let r : ℕ := 2^j
    ‖D.partition (single (2*r) f)‖^(2*r) ≤
      ‖D.partition (D.tile r f)‖ * ‖D.partition (n := 2*r) 1‖^(2*r-1) := by
  dsimp only
  rw [D.partition_single, D.partition_tile, ← D.trace_one]
  let r : ℕ := 2^j
  let A := D.matrix 1
  let B := D.matrix f
  change ‖(B*A^(2*r-1)).trace‖^(2*r) ≤ ‖((Bᴴ*B)^r).trace‖ * ‖(A^(2*r)).trace‖^(2*r-1)
  have hA : A.IsHermitian := D.matrix_one
  have hp : (A^(2*r)).PosSemidef := by
    have hg := posSemidef_conjTranspose_mul_self (A^r)
    rwa [(hA.pow r).eq, ← pow_add, ← two_mul] at hg
  rw [norm_trace_of_posSemidef ((posSemidef_conjTranspose_mul_self B).pow r),
    norm_trace_of_posSemidef hp]
  exact trace_dyadic A B hA j

/-- A tiled partition is bounded by the corresponding power of the partition for one pair. -/
theorem reduce (r : ℕ) [NeZero r] (f : I → ℂ) :
    ‖D.partition (D.tile r f)‖ ≤ ‖D.partition (D.tile 1 f)‖^r := by
  rw [D.partition_tile r f, D.partition_tile 1 f, pow_one]
  let B := D.matrix f
  have hB := posSemidef_conjTranspose_mul_self B
  change ‖((Bᴴ*B)^r).trace‖ ≤ ‖(Bᴴ*B).trace‖^r
  rw [norm_trace_of_posSemidef (hB.pow r), norm_trace_of_posSemidef hB]
  exact trace_gram_power_le B (Nat.pos_of_ne_zero (NeZero.ne r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess.Chain
end
