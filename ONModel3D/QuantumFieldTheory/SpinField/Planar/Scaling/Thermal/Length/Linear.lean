module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

/-! The thermal growth theorem from a separated macroscopic meeting,
a single-root bound, the ordinary interior comparison and the
all-lattice split estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

variable {D M : ℝ}

theorem Linear.Input.meeting (h : Linear.Input D) (hw : Wire.Input) : Nonempty (Meeting D) := by
  obtain ⟨c,hc,hd⟩ := hw.density D
  obtain ⟨ha⟩ := h.arrival
  exact ha.meeting hd hc

theorem Linear.Input.growth (h : Linear.Input 1) (hw : Wire.Input) (hM : 0 ≤ M)
    (hcomp : Comparison 1 M) (hp : NoPlateau) (ht : Current.BoundedTwist) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C := by
  obtain ⟨hm⟩ := h.meeting hw
  exact growth_of_twist hw hm hM hcomp hp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
