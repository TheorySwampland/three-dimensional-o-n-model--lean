module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Output

/-! The layer uses one complex map on each support. Its bound and its action on real arguments are simultaneous. -/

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
set_option maxHeartbeats 800000
variable (w : Stage M E U n b ha c D B)

variable {e : ℝ} (he : 1 ≤ e) (L : ℝ)

def first (he : 1 ≤ e) (L : ℝ) (u : Finset (Object (Cell (n*b)))) :
    ContinuousMultilinearMap ℂ (fun _ : u => Hull (Common E)) (Hull (Common E)) :=
  if hu : u ∈ source n b A ha then (w.output he L hu).choose else 0

theorem first_bound (hu : u ∈ source n b A ha) :
    ‖w.first he L u‖ ≤ share (M.toll A) L u * multiplier L (c*(e*D)*B*2) ^ u.card := by
  rw [first,dite_eq_left hu]
  exact (w.output he L hu).choose_spec.1

theorem first_real (hu : u ∈ source n b A ha) (x : ↥u → Common E) :
    w.first he L u (fun i => embed _ (c⁻¹ • x i)) = embed _ (e • w.dispatch hu x) := by
  rw [first,dite_eq_left hu]
  exact (w.output he L hu).choose_spec.2 x

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
