module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Index

/-! The reflection preserves the maximum of rooted sums and
commutes with the support height at reflected centers. -/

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

variable (h : Reversal c G r)

omit [Fintype X] in
theorem row (v : ↥(c.space ℝ G)) (x : X) :
    ‖(h.linear v).val x‖ = ‖v.val (r x)‖ := by
  rw [c.row,c.row]
  refine sum_bij (fun s _ => s.image r) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨h.valid s h₀,mem_image_of_mem _ h₁⟩
  · intro s _ t _ he
    exact (restore h.twice s).symm.trans
      ((congrArg (fun u : Finset X => u.image r) he).trans (restore h.twice t))
  · intro s hs
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hs
    refine ⟨s.image r,mem_filter.mpr ⟨h.valid s h₀,?_⟩,restore h.twice s⟩
    exact mem_image.mpr ⟨r x,h₁,h.twice x⟩
  intro s hs
  rw [h.entry s (mem_filter.mp hs).1,LinearIsometryEquiv.norm_map]

theorem cost (v : ↥(c.space ℝ G)) : ‖h.linear v‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun x =>
    (h.row v x).trans_le (norm_le_pi_norm v.val _)) ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (h.linear v))).mpr fun x => ?_
  have he := h.row v (r x)
  rw [h.twice] at he
  exact he.symm.trans_le (norm_le_pi_norm (h.linear v).val _)

def isometry : ↥(c.space ℝ G) ≃ₗᵢ[ℝ] ↥(c.space ℝ G) where
  toLinearEquiv := h.linear
  norm_map' := h.cost

omit [Fintype X] in
theorem height_map (s : Finset X) (hs : s.Nonempty) {u w : X → ℝ}
    (he : ∀ x, u x = w (r x)) : height w (s.image r) = height u s := by
  rw [height,height,dite_eq_left (hs.image r),dite_eq_left hs,sup'_image]
  exact congrArg (fun f => s.sup' hs f) (funext fun x => (he x).symm)

theorem change_apply {u w : X → ℝ} (he : ∀ x, u x = w (r x)) (v : ↥(c.space ℝ G)) :
    c.change G u (h.isometry v) = h.isometry (c.change G w v) := by
  refine c.equal ℝ G fun s hs => ?_
  change c.atSet ℝ G s (c.change G u (h.linear v)) =
    c.atSet ℝ G s (h.linear (c.change G w v))
  rw [c.change_apply,h.entry s hs,h.entry s hs,c.change_apply,
    height_map s (c.active s hs) he,map_smul]

end Reversal

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
