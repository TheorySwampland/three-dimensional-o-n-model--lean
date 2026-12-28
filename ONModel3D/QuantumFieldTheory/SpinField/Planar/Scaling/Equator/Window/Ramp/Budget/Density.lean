module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Finite

/-! A common product bound for arbitrary pairs of separated spin
records. The finite and infinite laws have the same cubic budget.
No limit of the magnetic field is used. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem finiteCover_of_twist (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ FiniteCover C 3 := by
  obtain ⟨C,hC,hf⟩ := Density.finite_far ht
  refine ⟨max C (Density.nearCost 15),lt_max_of_lt_left hC,?_⟩
  intro r hr c V W Λ σ h hh hu hw hv hi
  rcases le_total 15 (h * (r : ℝ)) with hl | hl
  · obtain ⟨s⟩ := hf r c V W Λ σ h hh hu hl hw hv hi
    exact ⟨s.raise (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · obtain ⟨s⟩ := Density.finite_near σ hr hh hw hv hl hi
    exact ⟨s.raise (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem covers_of_twist (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ FiniteCover C 3 ∧
      ∀ ν : ProbabilityMeasure (SpinConfiguration 2), IsFreeBoundaryState betaChi ν → Cover ν C 3 := by
  obtain ⟨C,hC,hf⟩ := finiteCover_of_twist ht
  refine ⟨C+1,by positivity,?_,fun _ hν => hf.cover hν⟩
  intro r hr c V W Λ σ h hh hu hw hv hi
  obtain ⟨s⟩ := hf r hr c V W Λ σ h hh hu hw hv hi
  exact ⟨s.raise (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity))⟩

theorem cover_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ Cover ν C 3 := by
  obtain ⟨C,hC,_,hc⟩ := covers_of_twist ht
  exact ⟨C,hC,hc _ hν⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
end
