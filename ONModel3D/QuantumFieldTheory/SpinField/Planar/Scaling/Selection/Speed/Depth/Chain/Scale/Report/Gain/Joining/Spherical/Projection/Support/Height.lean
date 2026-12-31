module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Cost

/-! Spatial reweighting multiplies each entire activity by the
exponential of the largest potential on its support. -/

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

def change (r : X → ℝ) : ↥(c.space ℝ G) ≃L[ℝ] ↥(c.space ℝ G) :=
  ((c.chart ℝ G).symm.trans (Reference.Locality.weight (fun s : ↥c.live => height r s.val))).trans (c.chart ℝ G)

omit [Fintype X] in
theorem change_apply (r : X → ℝ) (s : Finset X) (w : ↥(c.space ℝ G)) :
    c.atSet ℝ G s (c.change G r w) = exp (height r s) • c.atSet ℝ G s w := by
  by_cases hs : s ∈ c.live
  · obtain ⟨v,rfl⟩ := (c.chart ℝ G).surjective w
    rw [c.atSet_apply ℝ G s v hs,change,ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply,
      c.atSet_apply ℝ G s _ hs]
    rfl
  rw [atSet,dite_eq_right hs]
  simp

theorem weighted (r : X → ℝ) : (c.family ℝ G).Weights (c.change G r) r := by
  intro w s _
  change ‖c.atSet ℝ G s (c.change G r w)‖ = _ * ‖c.atSet ℝ G s w‖
  rw [change_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le]

omit [Fintype X] in
theorem one_height (r : X → ℝ) (x : X) : height r {x} = r x := by
  rw [height,dite_eq_left (singleton_nonempty x),sup'_singleton]


end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
