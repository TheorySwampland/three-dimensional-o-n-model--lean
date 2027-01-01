module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Canvas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Lower
import Mathlib.Tactic.Positivity

/-! The body is real. Its support coordinates embed and retract contractively in the common complexification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

def lower (n : ℕ) (ha : 0 ≤ A) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Cost.Lower (canvas n ha) (fun _ => Hull G) (Body n ha G) where
  map := (canvas n ha).real (fun _ => G)
  bound := (canvas n ha).real_bound (fun _ => G)

structure Record (n : ℕ) (ha : 0 ≤ A) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] where
  width : 0 < n
  sign : Body n ha G →L[ℝ] Body n ha G
  read : Multiset (Letters n G) → ℂ

namespace Record
variable (q : Record n ha G)

def board :
    Word.Board (canvas n ha) ((canvas n ha).extend (fun _ => G)) q.sign
      (fun _ : Cluster n => Hull G) where
  H := contact n A ha
  count := Atlas.count n
  positive := by have := q.width; unfold Atlas.count; positivity
  joint := q.read

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
