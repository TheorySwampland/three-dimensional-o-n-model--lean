module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Child
import Mathlib.Tactic.Positivity

/-! Charge each original support once using the real isolated operator norm. This fixes the derivative margin of the pressure tower. -/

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

theorem first_bound {T : ℝ} (ht : 0 ≤ T) (hl : T*(b:ℝ)^3 ≤ L-1)
    (h : ∀ i ∈ active (n*b) A ha, ‖operator w m i‖ ≤ T) :
    ‖(q.transition x y m he).first‖ ≤ L-1 := by
  refine (q.encoded x y m he).slope (q.menu x y).decoder (tracking x w) q.packet
    ht (by positivity : 0 ≤ (b:ℝ)^3) hl (fun z => (children w.positive z).le) ?_
  intro i hi v
  rw [unique x y (w := w) hi,sum_singleton]
  have h' := q.single_value x y m he hi v
  rw [h',Acceleration.Scalar.embed_norm]
  exact ((operator w m i).le_of_opNorm_le (h _ hi) _).trans_eq
    (congrArg (T * ·) (input_norm hi v).symm)

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
