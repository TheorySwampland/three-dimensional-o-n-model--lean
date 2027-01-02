module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase

/-! Place the scalar insertion on a specified concentric ring. The two reference radii are the same physical width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Critical Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Relay.Layout (Placed domain)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {m j L : ℕ} {K : Channel (width m) A}

def Reading (hc : Meet.Mixing.Interior K) (Q : Model (↥(domain m j) → A))
    (P : Sensor A 0 L) (N k d : ℕ) (c : Site) (B η α : ℝ)
    (Z : (↥(domain m j) → A) → Direction) : Prop :=
  ∃ h : Placed m N j d c,
    ∃ f : Entry.Output A (TreeJet.Layout.report m (j^N) d c) → Direction,
      Prediction Q k 1 ↑(TreeJet.Layout.outer m (j^N) d c) (h.sample hc) Z f B η ∧
      ((h.sample hc).reference P (Stress.Fixed.Construction.Mesh.Root.Block.center 0 L c) (width L*d) (width L*d)).mass k 1 f ≤
        α * ((d:ℝ)^3)⁻¹

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
