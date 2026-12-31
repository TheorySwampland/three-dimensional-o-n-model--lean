module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Actual

/-! Subtract the relative entropy from the local linear form. The
remaining four-corner difference is the change in information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def entropy (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (E : Set ℂ) :=
  Dyadic.region G x t z E - Corner.Mix.reading (Table.net G z E) x G.vacuum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice
