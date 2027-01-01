module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Port

/-! A reflected singleton in packaged units is exactly the singleton
at the reflected position, with the same local vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type*} [Fintype X] {c : Canvas X}
    {G : Finset X → Type*} [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    {r : X → X}

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : ℝ}
    {h : Reversal c G r} {u : Port G W K}

theorem one (c : Canvas X) (G : Finset X → Type*) [∀ s, NormedAddCommGroup (G s)]
    [∀ s, NormedSpace ℝ (G s)] (u : Port G W K) (x : X) (w : W) :
    c.put G u (Pi.single x w) = c.inject ℝ G {x} (u.pack x w) := by
  rw [put_apply,sum_eq_single_of_mem x (mem_univ _)]
  · rw [Pi.single_eq_same]
  intro y _ hy
  rw [Pi.single_eq_of_ne hy,map_zero,map_zero]

theorem Reversal.Compatible.single (hc : h.Compatible u) (x : X) (w : W) :
    h.isometry (c.inject ℝ G {x} (u.pack x w)) = c.inject ℝ G {r x} (u.pack (r x) w) := by
  rw [← c.one G u,← c.one G u,hc.write]
  refine congrArg (c.put G u) (funext fun y => ?_)
  by_cases hy : y = r x
  · subst y
    rw [h.twice,Pi.single_eq_same,Pi.single_eq_same]
  have hx : r y ≠ x := fun h' => hy ((h.twice y).symm.trans (congrArg r h'))
  rw [Pi.single_eq_of_ne hx,Pi.single_eq_of_ne hy]

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
