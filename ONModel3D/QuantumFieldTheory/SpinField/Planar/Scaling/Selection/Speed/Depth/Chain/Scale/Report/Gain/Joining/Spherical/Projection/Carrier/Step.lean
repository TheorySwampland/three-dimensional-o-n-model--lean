module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Regular

/-! Retain the local and spherical copies of every ordinary graph
in parallel. The mixed stream contributes to the common template
feedback and sends its direct arm to the mixed output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable (Q : E →L[ℝ] U) (S : U →L[ℝ] E) (q : V →L[ℝ] U)
    (a b : G →L[ℝ] V) (T : E × V →L[ℝ] E) (Y : E × V →L[ℝ] G)
    (R : G →L[ℝ] G)

def query : State E G →L[ℝ] E × V := regular.prod (a.comp mixed)

def step : State E G →L[ℝ] State E G :=
  ((T.comp (query a)).prod (Y.comp (query a) + R.comp picture)).prod (R.comp mixed)

theorem step_apply (x : State E G) :
    step a T Y R x = ((T (x.1.1,a x.2),Y (x.1.1,a x.2) + R x.1.2),R x.2) := rfl

def move : State E G →L[ℝ] State E G :=
  (enter S (q.comp b)).comp ((step a T Y R).comp (leave S (q.comp a)))

theorem move_enter (x : State E G) : move S q a b T Y R (enter S (q.comp a) x) =
    enter S (q.comp b) (step a T Y R x) := by
  rw [move,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,leave_enter]

theorem leave_move (x : State E G) : leave S (q.comp b) (move S q a b T Y R x) =
    step a T Y R (leave S (q.comp a) x) := by
  rw [move,ContinuousLinearMap.comp_apply,leave_enter,ContinuousLinearMap.comp_apply]

theorem move_single (x : E) : move S q a b T Y R (pure x) =
    ((T (x,0),Y (x,0)),0) := by
  rw [move,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,leave_pure]
  change ((T (x,a 0) + S (q (b (R 0))),Y (x,a 0)+R 0),R 0) = _
  rw [map_zero R,map_zero a,map_zero b,map_zero q,map_zero S,add_zero,add_zero]

theorem flow (x : State E G) : total (move S q a b T Y R x) =
    Y (query a (leave S (q.comp a) x)) + R (total x) := by
  rw [← keep S (q.comp b),leave_move]
  change Y (query a (leave S (q.comp a) x)) + R x.1.2 + R x.2 = _ + R (x.1.2+x.2)
  rw [map_add,add_assoc]

theorem high_input (hr : ∀ x, Q (S x) = x) (x : State E G) (hx : coordinate Q x = 0) :
    Q (leave S (q.comp a) x).1.1 + q (a x.2) = 0 :=
  (cancel Q S (q.comp a) hr x).trans hx

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
