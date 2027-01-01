module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Derivative

/-! For a one-cell direction both placements agree. The transfer has no
remaining support weight after moving to the prescribed parent cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

variable [CompleteSpace E]

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

theorem derivative_put {i : Finset (Cell (n*b))} (hi : i ∈ active (n*b) A ha)
    (z : Common E) :
    (q.transition x y m he).derivative 0 (put ha i z) =
      put ha (w.target {.inl i}) (operator w m i z) := by
  rw [q.derivative,sum_eq_single_of_mem i hi]
  · have h : Record.coordinate i (put ha i z) = z :=
      (canvas (n*b) ha).at_inject ℝ (fun _ => Common E) i hi z
    rw [h]
  intro j _ hj
  have h : Record.coordinate j (put ha i z) = 0 :=
    (canvas (n*b) ha).at_other ℝ (fun _ => Common E) hj z
  rw [h,map_zero,map_zero]

omit [CompleteSpace E] in
theorem operator_point (w : Stage M E U n b ha c D B) (i : Cell (n*b)) (z : Common E) :
    operator w m {i} z = w.point i (m.take {i} z - m.read {i} z • m.empty) := by
  have hp := Spherical.Projection.Carrier.positive m.base p (k:ℝ) 1
  rw [operator,Cost.Stage.target,Cost.one_route,card_singleton,w.point_eq,
    _root_.smul_apply,ContinuousLinearMap.comp_apply,centered,scale,card_singleton,
    _root_.smul_apply,map_smul,smul_inv_smul₀ hp.ne',
    _root_.sub_apply,ContinuousLinearMap.smulRight_apply]

theorem branch_one (i : Cell (n*b)) (z : Common E) :
    (q.transition x y m he).derivative 0 (put ha {i} z) =
      put ha {Cell.parent w.positive i} (w.point i (m.take {i} z - m.read {i} z • m.empty)) := by
  have hi : ({i} : Finset (Cell (n*b))) ∈ active (n*b) A ha :=
    (canvas (n*b) ha).point i
  rw [q.derivative_put x y m he hi z,operator_point,Cost.Stage.target,Cost.one_route]

theorem paired_one (i : Cell (n*b)) (z : Common E) :
    (q.paired x y a m he).derivative 0 (put ha {i} z) =
      put ha {Cell.parent w.positive i} (w.point i (m.take {i} z - m.read {i} z • m.empty)) := by
  rw [q.paired_derivative,_root_.smul_apply,_root_.add_apply]
  have h (e : Bool) :
      ((q.branch a e).transition x y m he).derivative 0 (put ha {i} z) =
        put ha {Cell.parent w.positive i} (w.point i (m.take {i} z - m.read {i} z • m.empty)) :=
    (q.branch a e).branch_one x y m he i z
  rw [h false,h true,← two_smul ℝ,inv_smul_smul₀ (two_ne_zero : (2:ℝ) ≠ 0)]

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
