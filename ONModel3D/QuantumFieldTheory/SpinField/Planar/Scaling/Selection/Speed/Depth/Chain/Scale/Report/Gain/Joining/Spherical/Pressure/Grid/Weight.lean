module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Mesh

/-! The weight acts on the full real support space. Its complex extension and projection retain the exact row estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)
variable {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

namespace Terms
variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

variable [CompleteSpace E]

variable {a τ : ℝ}

def weight (n : ℕ) (ha : 0 ≤ A) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (τ a : ℝ) (z : Atlas.Space) : Body n ha G ≃L[ℝ] Body n ha G :=
  (canvas n ha).change (fun _ => G) (Spherical.Projection.rate n τ a z)

omit [CompleteSpace E] in
theorem reach (ht : 0 ≤ τ) (hs : τ*A ≤ 1/8) (hr : 0 < a) (hn : 1 ≤ a*n)
    (z : Atlas.Space) :
    Distance.Reach (registration x y w) (Spherical.Projection.rate (n*b) τ a z)
      (Spherical.Projection.rate n τ a z) (q.invoice x y).l :=
  Distance.physical (route w.anchor w.positive ha) w.width
    ((by decide : 3 ≤ 4).trans w.scale) w.threshold hr ht hs hn z

omit [CompleteSpace E] in
theorem weighted_input (z : Atlas.Space) :
    Distance.Input (x.axis m he).ι (weight (n*b) ha (Common E) τ a z)
      (Spherical.Projection.rate (n*b) τ a z) :=
  Distance.extension (canvas (n*b) ha)
    (Canvas.form (fun _ => Common E)) (Spherical.Projection.rate (n*b) τ a z)

omit [CompleteSpace E] in
theorem weighted_output (z : Atlas.Space) :
    Distance.Output (q.menu x y).decoder.π (weight n ha (Common E) τ a z)
      (Spherical.Projection.rate n τ a z) :=
  Distance.projection (canvas n ha)
    (Canvas.form (fun _ => Common E)) (Spherical.Projection.rate n τ a z)

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
