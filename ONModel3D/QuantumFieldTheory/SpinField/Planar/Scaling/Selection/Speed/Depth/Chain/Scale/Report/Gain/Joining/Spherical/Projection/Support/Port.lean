module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Height

/-! Choose local units for singleton supports. In these units both
extraction and reinsertion commute with every spatial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Reference.Locality

namespace Canvas

variable {X Z W : Type*} [Fintype X] (c : Canvas X) (G : Finset X → Type*)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : ℝ}

structure Port (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (K : ℝ) where
  pack : ∀ x : X, W ≃L[ℝ] G {x}
  left : ∀ x, ‖(pack x).symm.toContinuousLinearMap‖ ≤ K
  right : ∀ x, ‖(pack x).toContinuousLinearMap‖ ≤ K

variable (u : Port G W K)

def put : (X → W) →L[ℝ] ↥(c.space ℝ G) :=
  ∑ x, (c.inject ℝ G {x}).comp ((u.pack x).toContinuousLinearMap.comp (ContinuousLinearMap.proj x))

def get : ↥(c.space ℝ G) →L[ℝ] (X → W) :=
  ContinuousLinearMap.pi fun x => (u.pack x).symm.toContinuousLinearMap.comp (c.atSet ℝ G {x})

theorem put_apply (v : X → W) :
    c.put G u v = ∑ x, c.inject ℝ G {x} (u.pack x (v x)) := by
  rw [put,_root_.sum_apply]
  rfl

theorem read_one (v : X → W) (x : X) : c.atSet ℝ G {x} (c.put G u v) = u.pack x (v x) := by
  rw [put_apply,map_sum,sum_eq_single_of_mem x (mem_univ _),c.at_inject ℝ G _ (c.point x)]
  exact fun y _ hy => c.at_other ℝ G (fun he => hy (singleton_inj.mp he.symm)) _

theorem read_many (v : X → W) {s : Finset X} (h : ∀ x : X, s ≠ {x}) :
    c.atSet ℝ G s (c.put G u v) = 0 := by
  rw [put_apply,map_sum]
  exact sum_eq_zero fun x _ => c.at_other ℝ G (h x) _

theorem retract (v : X → W) : c.get G u (c.put G u v) = v := by
  funext x
  change (u.pack x).symm (c.atSet ℝ G {x} (c.put G u v)) = v x
  rw [read_one,ContinuousLinearEquiv.symm_apply_apply]

omit [Fintype X] in
theorem get_change (r : X → ℝ) (v : ↥(c.space ℝ G)) :
    c.get G u (c.change G r v) = Reference.Locality.weight r (c.get G u v) := by
  funext x
  change (u.pack x).symm (c.atSet ℝ G {x} (c.change G r v)) =
    exp (r x) • (u.pack x).symm (c.atSet ℝ G {x} v)
  rw [change_apply,one_height,map_smul]

theorem put_change (r : X → ℝ) (v : X → W) :
    c.change G r (c.put G u v) = c.put G u (Reference.Locality.weight r v) := by
  refine c.equal ℝ G fun s _ => ?_
  rw [change_apply]
  by_cases h : ∃ x, s = {x}
  · obtain ⟨x,rfl⟩ := h
    rw [read_one,read_one,one_height]
    exact (map_smul (u.pack x) (exp (r x)) (v x)).symm
  rw [c.read_many G u v (not_exists.mp h),c.read_many G u _ (not_exists.mp h),smul_zero]

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
