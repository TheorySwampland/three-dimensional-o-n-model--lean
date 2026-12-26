module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Factor
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! The alternating real insertion with buffers of P transfer steps on its two sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

def coeff (k : ℕ) (j : Fin (k + 1)) : ℝ := (-1 : ℝ) ^ (k - j.val) * k.choose j.val

def difference (D : Matrix I I ℝ) (P k : ℕ) (X : Matrix I I ℝ) : Matrix I I ℝ :=
  ∑ j : Fin (k + 1), coeff k j • (D ^ (P + j.val) * X * D ^ (P + (k - j.val)))

theorem coeff_zero (j : Fin (0 + 1)) : coeff 0 j = 1 := by
  rw [Fin.eq_zero j]
  simp [coeff]

theorem difference_zero (D X : Matrix I I ℝ) (P : ℕ) :
    difference D P 0 X = D ^ P * X * D ^ P := by
  simp [difference, coeff_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
