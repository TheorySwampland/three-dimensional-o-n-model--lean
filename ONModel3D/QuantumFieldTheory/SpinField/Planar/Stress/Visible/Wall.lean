module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Square

/-! # Finite-volume minor bound for all orders and all chain lengths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


/-- The choice of the number of walls, their lattice scale and the
matrix size does not affect the common constant. -/
theorem continuousEstimate (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ContinuousEstimate C := by
  obtain ⟨C,hC,h⟩ := Cut.upper ht
  exact ⟨_,one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr zero_le_one)
    (one_le_pow₀ (one_le_pow₀ hC)), Budget.continuousEstimate h hC⟩

/-- Both endpoint families may consist of bounded Borel observables. -/
theorem finiteEstimate (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ FiniteEstimate C := by
  obtain ⟨C,hC,h⟩ := continuousEstimate ht
  exact ⟨C,hC,finiteEstimate_of_continuous h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
