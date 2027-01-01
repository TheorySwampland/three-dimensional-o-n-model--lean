module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Field

/-! The moving field has the internal symmetry used by the finite reader at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical

open MeasureTheory
open Recovery.Letter.Restart.Symmetry (Spin Group3 spin)
open Meet.Restart.Tagged.Omit (internal transform rotation_preserving)

def SignedLaw (μ : FieldLaw 2) : Prop :=
  ∀ s : Recovery.Letter.Restart.Symmetry.Spin, μ.map (fun ω => ω.comp (internal s)) = μ

variable {μ : FieldLaw 2} {Δ : ℝ}

theorem SignedLaw.of_orthogonal (h : Critical.Interaction.OrthogonalLaw μ) :
    SignedLaw μ := fun s => h (spin s)

theorem SignedLaw.preserving (h : SignedLaw μ) (s : Recovery.Letter.Restart.Symmetry.Spin) :
    MeasurePreserving (fun ω : Field 2 => ω.comp (internal s)) μ.toMeasure μ.toMeasure :=
  ⟨((internal s).precomp ℝ).continuous.measurable,congrArg ProbabilityMeasure.toMeasure (h s)⟩

theorem SignedLaw.transform_ae (h : SignedLaw μ) (hc : Stress.ConformalLaw μ Δ) (g : Group3) :
    MeasurePreserving (transform g) μ.toMeasure μ.toMeasure :=
  (h.preserving g.2).comp (rotation_preserving hc g.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
end
