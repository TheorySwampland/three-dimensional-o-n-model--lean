module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Piece

/-! No scalar correction or product of distinct labels occurs in the derivative at zero. -/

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

theorem derivative (v : Body (n*b) ha (Common E)) :
    (q.transition x y m he).derivative 0 v =
      ∑ i ∈ active (n*b) A ha, put ha (w.target {.inl i})
        (operator w m i (Record.coordinate i v)) :=
  ((q.transition x y m he).apply_zero (q.raw x y m he) v).trans
    (sum_congr rfl fun _ hi => q.piece x y m he hi v)

theorem point (i : Cell (n*b)) (v : Body (n*b) ha (Common E)) :
    (q.transition x y m he).single ({i} : Finset (Cell (n*b))) v =
      put ha {Cell.parent w.positive i}
        (Spherical.Projection.Price.weight b p (4*k) 1 •
          w.point i (centered m {i} (Record.coordinate {i} v))) := by
  have hi : ({i} : Finset (Cell (n*b))) ∈ active (n*b) A ha :=
    (canvas (n*b) ha).point i
  refine (q.piece x y m he hi v).trans ?_
  rw [operator,Cost.Stage.target,Cost.one_route,card_singleton,w.point_eq]
  rfl

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
