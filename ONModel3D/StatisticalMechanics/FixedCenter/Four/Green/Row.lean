module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Series
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-! The outer matrix uses the row-sum operator norm. Its entries may
themselves be operators. This separates the contraction of the scalar
transfer from the Euclidean operator norm used on each block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix
open scoped Matrix.Norms.Operator

variable {V R : Type*} [Fintype V] [DecidableEq V] [NormedRing R]
  [NormedAlgebra ℝ R] {M : Matrix V V R}

def Small (M : Matrix V V R) : Prop := ∀ i, ∑ j, ‖M i j‖ < 1

omit [NormedAlgebra ℝ R] in
theorem Small.norm_lt (h : Small M) : ‖M‖ < 1 := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff
    (by exact zero_lt_one)]
  intro i _
  rw [← NNReal.coe_lt_coe, NNReal.coe_sum, NNReal.coe_one]
  exact h i

variable [FiniteDimensional ℝ R]

theorem Small.inverse (h : Small M) : half M * half M * (1-M) = 1 := by
  have : CompleteSpace (Matrix V V R) := FiniteDimensional.completeSpace ℝ _
  exact left_inverse h.norm_lt

theorem Small.inverse' (h : Small M) : (1-M) * (half M * half M) = 1 := by
  have : CompleteSpace (Matrix V V R) := FiniteDimensional.completeSpace ℝ _
  exact right_inverse h.norm_lt

theorem Small.entry (h : Small M) (i j : V) :
    HasSum (fun n : ℕ => coeff n • (M ^ n) i j) (half M i j) := by
  have : CompleteSpace (Matrix V V R) := FiniteDimensional.completeSpace ℝ _
  let p : Matrix V V R →+ R := ⟨⟨fun A => A i j, rfl⟩, fun _ _ => rfl⟩
  exact (half_sum h.norm_lt).map p (continuous_id.matrix_elem i j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
