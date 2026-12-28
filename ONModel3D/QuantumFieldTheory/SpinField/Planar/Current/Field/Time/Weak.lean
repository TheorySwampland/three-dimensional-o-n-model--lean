module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

/-! The remaining input for the weak-field clock is the average
on a single translated window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

theorem bound_of_average
    (ha : ∀ {ρ F : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F → AverageAt ρ F)
    {η C₀ : ℝ} (hη : 0 < η) (hη' : η < 1/2) (hC : 1 ≤ C₀) (B : ℕ) :
    Bound η C₀ B :=
  bound_of Exchange.triangle ha hη hη' hC B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
