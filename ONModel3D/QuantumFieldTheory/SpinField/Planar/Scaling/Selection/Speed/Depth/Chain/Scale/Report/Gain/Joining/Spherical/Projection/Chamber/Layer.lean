module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Canvas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Projection

/-! An equivariant transfer restricted to an actual signed sheet
still agrees after inclusion, for the nonlinear and the linear maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open scoped Classical
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {E W G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Canvas X) (d : Canvas Y)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {c d} {r : E →L[ℝ] E} {a : Projection.Section E W} {ε : ℝ}

theorem lift_signed (s : Signed a r ε) (hr : ∀ x, ‖r x‖ = ‖x‖) (h : ε^2 = 1) :
    Signed (lift c a) (each c r) ε := by
  refine ⟨lift_norm c a s.norm (s.contract hr h),fun y => ?_,fun x => ?_⟩
  · refine c.equal ℝ (fun _ => E) fun i hi => ?_
    change c.atSet ℝ _ i (each c r (each c a.push y)) =
      c.atSet ℝ _ i (ε • each c a.push y)
    rw [each_at _ _ _ hi,map_smul,each_at _ _ _ hi,s.fixed]
  refine c.equal ℝ (fun _ => E) fun i hi => ?_
  change c.atSet ℝ _ i (each c a.push (each c a.pull x)) =
    c.atSet ℝ _ i (shadow (each c r) ε x)
  rw [each_at _ _ _ hi,each_at _ _ _ hi,s.average,shadow_apply,shadow_apply,
    map_smul,map_add,map_smul,each_at _ _ _ hi]

theorem commute (s : Signed a r ε) (hr : ∀ x, ‖r x‖ = ‖x‖) (h : ε^2 = 1)
    (f : Body c E → Body d E) (x : Body c W)
    (hf : each d r (f ((lift c a).push x)) = ε • f ((lift c a).push x)) :
    (lift d a).push ((lift d a).pull (f ((lift c a).push x))) = f ((lift c a).push x) :=
  (lift_signed (c := d) s hr h).project h hf

theorem differential (s : Signed a r ε) (hr : ∀ x, ‖r x‖ = ‖x‖) (h : ε^2 = 1)
    (z : ℝ) (A : Body c E →L[ℝ] Body d E)
    (hA : ∀ y, each d r (A y) = A (each c r y)) (x : Body c W) :
    (lift d a).push (reduce c d a A z x) = z • A ((lift c a).push x) := by
  change (lift d a).push (z • (lift d a).pull (A ((lift c a).push x))) = _
  rw [map_smul]
  refine congrArg (z • ·) (commute s hr h A x ?_)
  rw [hA,(lift_signed (c := c) s hr h).fixed,map_smul]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
