module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Mirror

/-! For the common orientation, reflection permutes the singleton
coordinates without changing the local vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type*} [Fintype X] {c : Canvas X}
    {G : Finset X → Type*} [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    {r : X → X}

namespace Reversal

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : ℝ}
    (h : Reversal c G r) (u : Port G W K)

def Compatible : Prop := ∀ (x : X) (v : X → W),
  h.map {x} (c.point x) (c.atSet ℝ G (({x} : Finset X).image r) (c.put G u v)) =
    u.pack x (v (r x))

variable {h u}

theorem Compatible.read (hc : h.Compatible u) (v : ↥(c.space ℝ G)) (x : X) :
    c.get G u (h.isometry v) x = c.get G u v (r x) := by
  change (u.pack x).symm (c.atSet ℝ G {x} (h.linear v)) = _
  have he (z : X) : c.atSet ℝ G {z} (c.put G u (c.get G u v)) = c.atSet ℝ G {z} v := by
    rw [c.read_one G u]
    exact (u.pack z).apply_symm_apply _
  have hs : c.atSet ℝ G (({x} : Finset X).image r) (c.put G u (c.get G u v)) =
      c.atSet ℝ G (({x} : Finset X).image r) v := by
    rw [image_singleton,he]
  rw [h.entry _ (c.point x),← hs,hc,ContinuousLinearEquiv.symm_apply_apply]

theorem Compatible.write (hc : h.Compatible u) (v : X → W) :
    h.isometry (c.put G u v) = c.put G u (fun x => v (r x)) := by
  refine c.equal ℝ G fun s hs => ?_
  change c.atSet ℝ G s (h.linear (c.put G u v)) = _
  rw [h.entry s hs]
  by_cases he : ∃ x, s = {x}
  · obtain ⟨x,rfl⟩ := he
    rw [c.read_one G u]
    exact hc x v
  have hm : ∀ y, s.image r ≠ {y} := by
    intro y hy
    apply he
    refine ⟨r y,?_⟩
    rw [← restore h.twice s,hy,image_singleton]
  rw [c.read_many G u v hm,c.read_many G u _ (not_exists.mp he),map_zero]

end Reversal

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
