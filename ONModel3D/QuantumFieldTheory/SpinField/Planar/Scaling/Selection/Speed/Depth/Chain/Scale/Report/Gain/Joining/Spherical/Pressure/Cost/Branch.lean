module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Isolated

/-! The isolated graph push preserves the raw spherical measure on each valid graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

open Spherical.Projection.Carrier
open Real (exp)
open Acceleration.Scalar

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {c D B : ℝ} {i : Finset (Cell (n*b))}

namespace Stage
variable (w : Stage M E U n b ha c D B)

theorem alone_read (hi : (contact (n*b) A ha).Connected i) (hs : i.card ≠ 1)
    (g : M.Label Cell.center (1/((n*b:ℕ):ℝ)) i)
    (v : Common E) (hv : Spherical.Projection.Carrier.total v =
      M.raw (1/((n*b:ℕ):ℝ)) g.val) :
    Spherical.Projection.Carrier.total (w.aloneOp i v) = M.raw (1/(n:ℝ)) g.val := by
  rw [aloneOp,dite_eq_left hi,ite_eq_right hs]
  exact assign_read (alone_route w.positive w.anchor i) w.width w.scale hi w.threshold
    w.room w.S _ g v hv

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
