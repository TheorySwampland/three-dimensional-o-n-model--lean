module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Canvas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Mirror

/-! The restriction is natural for spatial reflection. The two
reversal maps may act on different graph spaces. -/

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

variable {c d} {r : X → X} {t : Y → Y}
    (u : Canvas.Reversal c (fun _ => E) r)
    (v : Canvas.Reversal c (fun _ => W) r)
    (u' : Canvas.Reversal d (fun _ => E) t)
    (v' : Canvas.Reversal d (fun _ => W) t)

theorem reflect_each (f : E →L[ℝ] W)
    (hf : ∀ i (hi : i ∈ c.live) x, f (u.map i hi x) = v.map i hi (f x))
    (x : Body c E) :
    each c f (u.isometry x) = v.isometry (each c f x) := by
  refine c.equal ℝ (fun _ => W) fun i hi => ?_
  change c.atSet ℝ _ i (each c f (u.linear x)) = c.atSet ℝ _ i (v.linear (each c f x))
  rw [each_at _ _ _ hi,u.entry i hi,v.entry i hi,each_at _ _ _ (u.valid i hi),hf]

theorem natural (o : Projection.Section E W)
    (hp : ∀ i (hi : i ∈ c.live) x, o.push (v.map i hi x) = u.map i hi (o.push x))
    (hq : ∀ i (hi : i ∈ d.live) x, o.pull (u'.map i hi x) = v'.map i hi (o.pull x))
    (T : Body c E →L[ℝ] Body d E)
    (hT : ∀ x, T (u.isometry x) = u'.isometry (T x))
    (z : ℝ) (x : Body c W) :
    reduce c d o T z (v.isometry x) = v'.isometry (reduce c d o T z x) := by
  change z • each d o.pull (T (each c o.push (v.isometry x))) =
    v'.isometry (z • each d o.pull (T (each c o.push x)))
  rw [reflect_each v u _ hp,hT,reflect_each u' v' _ hq,map_smul]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
