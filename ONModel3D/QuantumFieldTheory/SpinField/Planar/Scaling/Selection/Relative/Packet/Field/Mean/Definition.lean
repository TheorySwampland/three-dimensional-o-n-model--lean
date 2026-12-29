module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report

/-! Read one finite table by averaging over the private letters
conditionally on the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A]

def mean (W : Reader A) (n : ℕ) (f : (↥(box n) → A) → ℝ) (ω : Field 2) :=
  ∑ x, f x * probability W (box n) x ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
