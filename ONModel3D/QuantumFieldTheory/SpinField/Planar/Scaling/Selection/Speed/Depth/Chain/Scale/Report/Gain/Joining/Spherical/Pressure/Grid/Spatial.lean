module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Weight

/-! Control the change of the spherical graph derivative on every admissible weighted real space. -/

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

theorem spatial {a τ : ℝ} (ht : 0 ≤ τ) (hs : τ*A ≤ 1/8) (hr : 0 < a) (hn : 1 ≤ a*n)
    (z : Atlas.Space) {v : Body (n*b) ha (Common E)} (hv : ‖v‖ ≤ R)
    (u : Body (n*b) ha (Common E)) :
    let T := q.transition x y m he
    ‖weight n ha (Common E) τ a z ((T.derivative v - T.derivative 0) u)‖ ≤
      Distance.price R (2*(2*Z)) * ‖v‖ * ‖weight (n*b) ha (Common E) τ a z u‖ :=
  Distance.derivative (q.encoded x y m he) (q.menu x y).decoder (tracking x w) q.packet
    (q.reach x y ht hs hr hn z) (q.spare x y m he)
    (weighted_input x m he z) (q.weighted_output x y z) hv u

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
