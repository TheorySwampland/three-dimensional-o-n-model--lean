module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A subprobability on a finite test set and symmetric kernels with
a weighted four-thirds moment in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle

variable {I : Type*} [Fintype I]

structure Row (w : I → ℝ) (G : I → I → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  entry : ∀ i j, 0 ≤ G i j ∧ G i j = G j i
  row : ∀ i, (∑ j, w j * G i j ^ (4/3:ℝ)) ≤ C ^ (4/3:ℝ)

def quadruple (w : I → ℝ) (G H : I → I → ℝ) :=
  ∑ a, ∑ b, ∑ c, ∑ d, w a*w b*w c*w d*G a b*H b c*H c d*H d a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle
end
