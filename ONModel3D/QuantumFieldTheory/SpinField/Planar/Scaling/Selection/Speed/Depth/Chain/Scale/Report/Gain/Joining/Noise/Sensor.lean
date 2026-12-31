module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor

/-! At resolution n the same reader samples independent private
letters after dilation of the hidden field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

def fine (h : ℝ) (n : ℕ) (W : Reader A) : Sensor (Field 2) A where
  read ω i := W.sensor.read (D h n ω) i
  measurable i a := (W.sensor.measurable i a).comp (Letter.Packet.Sensor.measurable h n)

theorem fine_read (W : Reader A) (ω : Field 2) (i : Site) :
    (fine h n W).read ω i = W.law (Meet.Restart.shift i (D h n ω)) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
