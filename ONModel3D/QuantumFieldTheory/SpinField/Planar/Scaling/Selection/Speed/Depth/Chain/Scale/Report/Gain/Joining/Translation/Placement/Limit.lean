module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Fixed

/-! The same finite-depth channel converges after transporting the local letters to a new chart. The input is the common unweighted stationary iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

open Selection.Letter.Packet.Field (probability rebase)
open Selection.Letter.Packet.Sensor (Approaches)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
variable {Q : FieldLaw 2} {W : Reader A} {K : Channel (width m) A} {c : Spacing}

open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Sensor (preserving)

variable {V : Reader (Word A m)}

def word_sequence (s : System Q Δ) (hc : Meet.Mixing.Interior K)
    (h : Approaches (Q.map fun ω => c.val • ω) (fun k => (step Δ K)^[k] U) W)
    (hp : ∀ ω, p.law (values tests ω) = (rebase Q c U).law ω) (hf : Fixed p)
    (hv : ∀ ω x, (V.law ω).mass x = probability (rebase Q c W) (box m) x (D Δ m ω)) :
    Sequence (normalizedLaw Q) V where
  p k := bundle Δ m ((channel Δ (Meet.Terminal.rule hc 0))^[k] p)
  fixed k := (hf.iterate Δ (Meet.Terminal.rule hc 0) k).bundle Δ m
  limit x := by
    have hl := Carrier.Spin.Joint.approach_square s (preserving s.normalized m) h (box m) x
    simp only [bundle_law hp Δ hc,hv]
    exact hl.limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
