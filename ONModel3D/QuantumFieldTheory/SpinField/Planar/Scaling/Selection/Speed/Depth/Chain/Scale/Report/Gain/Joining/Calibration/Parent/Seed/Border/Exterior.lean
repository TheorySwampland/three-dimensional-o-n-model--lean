module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Item
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Exterior

/-! Read the far coefficient on each rotated outer endpoint at unit scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {r : ℕ}

def Far (M : Motor F T r o) (W : Flow.Family → ℝ) : Prop :=
  ∀ (g : Group3) (j : Fin r) (f : Finset Item → ℝ),
    (∑ i, M.far.form W (i,j) * (polarity g.2 (F.topWord i Frame.unit.2) *
      f ((nodes (F.topWord i Frame.unit.2)).image (Cube.item g)))) =
      ∑ i, M.far.form W (i,j) * f (nodes (F.topWord i Frame.unit.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
