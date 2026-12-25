module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The Schatten norms of finite real matrices, positive/dominance.md.
Definitions only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

/-- The singular values of a matrix, indexed by its columns. -/
def singular (M : Matrix m n ℝ) (i : n) : ℝ :=
  Real.sqrt ((isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- The Schatten norm with the exponent `p`. -/
def norm (p : ℝ) (M : Matrix m n ℝ) : ℝ := (∑ i, singular M i ^ p) ^ (1/p)

/-- The operator norm, the largest singular value. -/
def top (M : Matrix m n ℝ) : ℝ := ⨆ i, singular M i

/-- The order of symmetric matrices. -/
def Below (A B : Matrix n n ℝ) : Prop := (B - A).PosSemidef

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
