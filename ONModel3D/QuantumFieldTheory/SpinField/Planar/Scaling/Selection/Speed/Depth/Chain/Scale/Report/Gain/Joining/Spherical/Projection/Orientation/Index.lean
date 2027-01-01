module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Port
public import Mathlib.LinearAlgebra.Pi

/-! Reindex every support of a rooted activity by a common reflection.
The coefficient spaces may differ across reflected supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type*} [Fintype X] {c : Canvas X}
    {G : Finset X → Type*} [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    {r : X → X}

structure Reversal (c : Canvas X) (G : Finset X → Type*)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)] (r : X → X) where
  twice : Function.Involutive r
  valid : ∀ s ∈ c.live, s.image r ∈ c.live
  map : ∀ s ∈ c.live, G (s.image r) ≃ₗᵢ[ℝ] G s

namespace Reversal

variable (h : Reversal c G r)

omit [Fintype X] in
theorem restore (twice : Function.Involutive r) (s : Finset X) :
    (s.image r).image r = s := by
  rw [image_image,twice.comp_self,image_id]

omit [Fintype X] in
theorem membership (twice : Function.Involutive r) (s : Finset X) (x : X) :
    r x ∈ s.image r ↔ x ∈ s := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    rwa [← twice.injective he]
  exact mem_image_of_mem r

def index : Equiv.Perm ↥c.live :=
  Function.Involutive.toPerm (fun s : ↥c.live => ⟨s.val.image r,h.valid _ s.property⟩)
    (fun s => Subtype.ext (restore h.twice s.val))

def linear : ↥(c.space ℝ G) ≃ₗ[ℝ] ↥(c.space ℝ G) :=
  ((c.chart ℝ G).symm.toLinearEquiv.trans
    (LinearEquiv.piCongrLeft' ℝ (fun s : ↥c.live => G s.val) h.index)).trans
    ((LinearEquiv.piCongrRight
      (fun s : ↥c.live => (h.map s.val s.property).toLinearEquiv)).trans
        (c.chart ℝ G).toLinearEquiv)

omit [Fintype X] in
theorem entry (s : Finset X) (hs : s ∈ c.live) (v : ↥(c.space ℝ G)) :
    c.atSet ℝ G s (h.linear v) = h.map s hs (c.atSet ℝ G (s.image r) v) := by
  obtain ⟨v,rfl⟩ := (c.chart ℝ G).surjective v
  let w : c.Values G := fun i => h.map i.val i.property (v (h.index.symm i))
  have he : h.linear (c.chart ℝ G v) = c.chart ℝ G w := by
    change c.chart ℝ G ((fun x : c.Values G =>
      (fun i : ↥c.live => h.map i.val i.property (x (h.index.symm i))))
      ((c.chart ℝ G).symm (c.chart ℝ G v))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [he,c.atSet_apply ℝ G s w hs,c.atSet_apply ℝ G _ _ (h.valid s hs)]
  rfl

end Reversal

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
