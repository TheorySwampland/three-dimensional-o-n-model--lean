module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Invoice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Entry

/-! The single and many input cases furnish the real branch of the same first registration. -/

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

def direct (w : Stage M E U n b ha c D B) (j : Cluster (n*b))
    (z : ↥j → Common E) : Common E :=
  if hj : j ∈ source n b A ha then w.dispatch hj z else 0

theorem first_real (j : Cluster (n*b)) (hj : j ∈ source n b A ha) (v : ↥j → Common E) :
    w.first q.charge δ j (fun i => embed _ (c⁻¹ • v i)) =
      embed _ (extra b p D • direct w j v) := by
  rw [direct,dite_eq_left hj]
  exact w.first_real q.charge δ hj v

def process (q : Terms w k p δ R Z H L C) :
    Cost.Process (g := x.layer) (h := y.layer) (q.invoice x y) (Common E) c (extra b p D) where
  op := w.first q.charge δ
  run := direct w
  fee j _ := (Real.exp_pos ((M.toll A+2)*Geometry.total j-j.card*δ)).le
  cost _ hj := w.first_bound q.charge δ hj
  real := q.first_real

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
