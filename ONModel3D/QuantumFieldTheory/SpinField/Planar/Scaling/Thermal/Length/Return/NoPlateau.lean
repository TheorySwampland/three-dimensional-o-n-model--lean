module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Existence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Axial

/-! Uniform exclusion of arbitrarily long intervals on which the
second harmonic stays comparable to the magnetic square. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

theorem Meeting.noPlateau {D c : ℝ} (h : Meeting D) (hD : 0 < D) (hc : 0 < c)
    (hd : Density D c) (hg : WindowGap D) : NoPlateau :=
  noPlateau_of_selected_in hD hc hd h hg (fun _ _ _ _ _ _ h => h.zero_two)

theorem noPlateau (hw : Wire.Input) (h : Meeting 1) (hg : WindowGap 1) : NoPlateau := by
  obtain ⟨c,hc,hd⟩ := hw.density 1
  exact h.noPlateau one_pos hc hd hg

/-- One positive exponent works simultaneously for the two-sided
susceptibility and harmonic ratio bounds throughout the mass window. -/
theorem Meeting.powers {D c : ℝ} (h : Meeting D) (hD : 0 < D) (hc : 0 < c)
    (hd : Density D c) (hg : WindowGap D) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 1 ≤ C ∧ Return.Powers D η C :=
  h.powers_of_noPlateau hc hd hg (h.noPlateau hD hc hd hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
