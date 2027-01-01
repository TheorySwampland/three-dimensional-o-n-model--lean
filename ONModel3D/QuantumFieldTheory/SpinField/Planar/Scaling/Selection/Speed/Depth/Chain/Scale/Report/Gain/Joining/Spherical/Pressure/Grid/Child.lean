module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Operator

/-! The parent count in the derivative estimate is exactly cubic. -/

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

variable {i : Finset (Cell (n*b))}

theorem children (hb : 0 < b) (y : Cell n) :
    ((Space.Label.below (Cell.parent hb) y).card:ℝ) = (b:ℝ)^3 := by
  have hs : {x : Cell (n*b) | Cell.parent hb x = y} = ↑(Space.Label.below (Cell.parent hb) y) := by
    ext
    simp [Space.Label.below]
  have h := Cell.fiber hb y
  rw [hs,Set.ncard_coe_finset] at h
  rw [h,Nat.cast_pow]

omit [CompleteSpace E] in
theorem input_norm (hi : i ∈ active (n*b) A ha) (v : Body (n*b) ha (Common E)) :
    ‖(canvas (n*b) ha).atSet ℂ (fun _ => Hull (Common E)) i
        ((canvas (n*b) ha).extend (fun _ => Common E) v)‖ =
      ‖Record.coordinate i v‖ :=
  (congrArg norm ((Canvas.form (fun _ => Common E)).read_extension (canvas (n*b) ha) v hi)).trans
    (Acceleration.Scalar.embed_norm _)

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
