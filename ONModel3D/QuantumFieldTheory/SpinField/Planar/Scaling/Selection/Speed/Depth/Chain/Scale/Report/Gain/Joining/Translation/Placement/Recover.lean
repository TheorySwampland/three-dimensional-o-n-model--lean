module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Finer

/-! The approximating channel sequence at a fixed descendant has the same error as at the original Euclidean site. -/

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

variable {B : Type} [Fintype B] {Y : Reader B} {μ : FieldLaw 2} {V : Set (Point 2)}
    {n k N : ℕ} {Z : Finset Site} {y : Site} {a : Decoder Index A}
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band.Tree (offset child)

open Selection.Letter.Packet.Field.Radial (System)

def fine_sequence (s : System Q Δ)
    (h : Approaches (Q.map fun ω => c.val • ω) (fun k => (step Δ K)^[k] U) W)
    (hc : Meet.Mixing.Interior K) (hp : ∀ ω, p.law (values tests ω) = (rebase Q c U).law ω)
    (hf : Fixed p) (ha : ∀ ω, a.law (values tests ω) = (rebase Q c W).law ω)
    (n : ℕ) (y : Site) :
    Sequence (normalizedLaw Q) (evaluation (view Δ m n y a) tests) where
  p k := view Δ m n y ((channel Δ (Meet.Terminal.rule hc 0))^[k] p)
  fixed k := (hf.iterate Δ (Meet.Terminal.rule hc 0) k).view Δ m n y
  limit x := by
    have hl := Carrier.Spin.Joint.approach_square s (zoom_preserves s.normalized m n y)
      h {0} (fun _ => x)
    simp only [evaluation,view,tree_values,iterate_law hp Δ hc,ha]
    simpa only [Function.comp_apply,probability_one] using hl.limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
