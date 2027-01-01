module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Process

/-! On real graph inputs each label is exactly the normalized image of the retained atoms. -/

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

def encoded (q : Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H) (he : x.Even m) :=
  (x.axis m he).label (q.parameters x) (q.process x y) le_rfl

def value (q : Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H) (he : x.Even m) :=
  (x.axis m he).value (q.process x y)

theorem read {v : Body (n*b) ha (Common E)} (hv : ‖v‖ ≤ R+R)
    {j : Cluster (n*b)} (hj : j ∈ source n b A ha) :
    (q.encoded x y m he).run j ((canvas (n*b) ha).extend (fun _ => Common E) v) =
      embed _ (extra b p D • q.value x y m he v j) :=
  (x.axis m he).entry (q.parameters x) (q.process x y) le_rfl hv hj

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
