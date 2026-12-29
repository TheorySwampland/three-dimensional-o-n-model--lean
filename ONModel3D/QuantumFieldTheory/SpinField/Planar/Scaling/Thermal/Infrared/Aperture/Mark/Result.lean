module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Full

/-! Both estimates on the marked bridges are made in the same
free graph. They exclude the plateau without any prior strict
exponent for the second harmonic. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

theorem tests (ht : Current.BoundedTwist) : Tests := by
  obtain ⟨hb⟩ := bounds ht
  intro γ u H hH h V hm
  have hl := late hb h hH V hm
  exact ⟨hl,Saving.saving hb h hH V hm hl⟩

theorem power (ht : Current.BoundedTwist) :
    ∃ α L : ℝ, 0 < α ∧ 0 < L ∧ Strict 1 α L :=
  strict ht (tests ht)

theorem interval (ht : Current.BoundedTwist) (D : ℝ) :
    ∃ η C : ℝ, Saving.Interval D η C :=
  Saving.interval_of_tests ht (tests ht) D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
