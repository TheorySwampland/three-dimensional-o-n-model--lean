module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Mass.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect

/-! One attaining contraction for a finite sum bounds its mass by the
sum of the individual rectangular masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I J L : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem mass_finset_sum_le (s : Finset L) (X : L → Matrix I J ℝ) :
    mass (∑ l ∈ s, X l) ≤ ∑ l ∈ s, mass (X l) := by
  obtain ⟨B,hB,he⟩ := mass_attain (∑ l ∈ s, X l)
  rw [← he,Matrix.sum_mul,trace_sum]
  exact Finset.sum_le_sum fun l _ => (le_abs_self _).trans (mass_test (X l) B hB)

theorem mass_sum_le [Fintype L] (X : L → Matrix I J ℝ) :
    mass (∑ l, X l) ≤ ∑ l, mass (X l) :=
  mass_finset_sum_le Finset.univ X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
