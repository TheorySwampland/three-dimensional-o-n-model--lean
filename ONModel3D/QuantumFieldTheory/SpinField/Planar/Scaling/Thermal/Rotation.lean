module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Upper

/-! The variance in a single temperature-window limit is rotation
invariant. The uniform upper growth estimate therefore needs only
the exclusion of the Newton covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.rotationalVariance (h : InWindow D P) :
    OrderedPhase.Spectral.RotationalVariance P first := by
  have hr := h.angular
  obtain ⟨_, _, hu, _, hl⟩ := h
  exact rotationalVariance_of_density hu hl (pairDensity_limit hu hl) hr

theorem upper_of_not_newton (hn : ∀ P, InWindow D P → ¬ Newton P) :
    ∃ δ B : ℝ, 0 < δ ∧ Upper D (2-δ) B :=
  upper (fun _ h => h.rotationalVariance) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
