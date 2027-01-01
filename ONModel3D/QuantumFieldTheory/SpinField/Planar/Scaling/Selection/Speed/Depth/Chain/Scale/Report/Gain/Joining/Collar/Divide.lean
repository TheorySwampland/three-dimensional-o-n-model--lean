module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Draw

/-! Supply all three regions and the conditional letter kernel on
one sequence. The exterior test determines its own finite cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Letter.Packet.Field.Annulus (within beyond band)
open Division (center Covers)

variable {i : Site} {n k : ℕ} {R : ℝ}

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

open Critical MeasureTheory
open Division (Divides)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {Δ : ℝ} {W : Reader A} {q : Letters A} {L : ℕ} {d C : ℝ}

theorem divides (hμ : Stress.ConformalLaw μ Δ) (hw : Meet.Restart.Tight W)
    (hq : Trace.Strict q) (he : W.sensor.draw μ = q)
    (hd : 0 < d) (h : Passage.Collar q L d C) (hR : 0 < R) :
    Divides μ q (fun n => Noise.fine Δ n W)
      (within 0 R) (beyond 0 R) (band 0 R) (inner R) (outer R) (annulus R) where
  left := inner_covers hR
  right := outer_covers hR
  middle := middle_covers R
  draw n := (Noise.mapped hμ n W).trans he
  localize := .of_forall fun _ _ hi b => location hi hw Δ b
  separate := separation hR hq hd h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
