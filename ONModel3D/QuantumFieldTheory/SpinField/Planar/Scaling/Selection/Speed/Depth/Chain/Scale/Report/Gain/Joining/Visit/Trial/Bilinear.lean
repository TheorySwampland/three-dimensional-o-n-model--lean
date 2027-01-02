module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Closing.Moving

/-! A single bounded bilinear family supplies the drift correction for all coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Closing

open Filter Meet Selection.Path.Series Network

variable {κ X : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev BilinearResponse (l : Filter ℕ) (F : Flow.Frame κ) (v : Family ℕ X X)
    (P : (ℕ → X → ℕ → X → F.Tone → ℝ) → Prop) : Prop :=
  ∃ G : Family ℕ X (X →L[ℝ] X →L[ℝ] Table.Map F.Tone),
    BoundedCoeff l G ∧ P (fun s x n y i => productTerm G v s x n y i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Closing
end
