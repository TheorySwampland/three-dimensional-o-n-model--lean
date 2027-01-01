module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Tracks

/-! A componentwise map between carrier spaces. The operator price
and the isometry identity use the maximum norm of the three coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

def frame (a : E →L[ℝ] W) (b : G →L[ℝ] V) : State E G →L[ℝ] State W V :=
  (a.prodMap b).prodMap b

theorem frame_apply (a : E →L[ℝ] W) (b : G →L[ℝ] V) (x : State E G) :
    frame a b x = ((a x.1.1,b x.1.2),b x.2) := rfl

theorem frame_pure (a : E →L[ℝ] W) (b : G →L[ℝ] V) (x : E) :
    frame a b (Carrier.pure x) = Carrier.pure (a x) := by
  change ((a x,b 0),b 0) = ((a x,(0:V)),(0:V))
  rw [map_zero]

variable {a : E →L[ℝ] W} {b : G →L[ℝ] V}

theorem frame_cost (ha : ∀ x, ‖a x‖ ≤ ‖x‖) (hb : ∀ x, ‖b x‖ ≤ ‖x‖)
    (x : State E G) : ‖frame a b x‖ ≤ ‖x‖ :=
  Carrier.estimate _ ((ha _).trans (Carrier.first x)) ((hb _).trans (Carrier.second x))
    ((hb _).trans (Carrier.third x))

theorem frame_norm (ha : ∀ x, ‖a x‖ = ‖x‖) (hb : ∀ x, ‖b x‖ = ‖x‖)
    (x : State E G) : ‖frame a b x‖ = ‖x‖ := by
  simp only [frame_apply,Prod.norm_def,ha,hb]

variable (o : Projection.Section E W) (h : ε^2 = 1)

def split : Projection.Section (State E (N Graph)) (State W (sheet ε)) where
  push := frame o.push (axis h).push
  pull := frame o.pull (axis h).pull
  identity x := by simp only [frame_apply,o.identity,(axis h).identity]

theorem split_norm (ho : ∀ x, ‖o.push x‖ = ‖x‖) (x : State W (sheet ε)) :
    ‖(split o h).push x‖ = ‖x‖ := frame_norm ho (signed h).norm x

theorem split_cost (ho : ∀ x, ‖o.pull x‖ ≤ ‖x‖) (x : State E (N Graph)) :
    ‖(split o h).pull x‖ ≤ ‖x‖ := frame_cost ho (contract h) x

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
