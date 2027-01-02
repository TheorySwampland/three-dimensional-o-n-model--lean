module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Anchor

/-! An involution preserving contact carries connected pieces, admissible
families and marked corrections to their images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open scoped Classical

variable {X : Type} {G : Gas X} {f : X → X} {s t : Finset X}
structure Preserves (G : Gas X) (f : X → X) : Prop where
  twice : Function.Involutive f
  edge : ∀ x y, G.clash x y → G.clash (f x) (f y)

namespace Preserves

variable (h : Preserves G f)

include h in
theorem iff (x y : X) : G.clash (f x) (f y) ↔ G.clash x y := by
  refine ⟨fun e => ?_,h.edge _ _⟩
  simpa only [h.twice _] using h.edge _ _ e

variable [d : DecidableEq X]
include h

theorem double (s : Finset X) : (s.image f).image f = s := by
  rw [image_image,h.twice.comp_self,image_id]

theorem bundles : Preserves (blocks G) (fun t => t.image f) := by
  refine ⟨h.double,?_⟩
  rintro u v (rfl|he)
  · exact .inl rfl
  exact .inr fun ha => he fun x hx y hy hxy =>
    ha _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (h.edge _ _ hxy)

theorem connected (hc : G.Connected s) : G.Connected (s.image f) := by
  have hd := image_connected hc h.edge
  exact (congrArg (fun e => G.Connected (@Finset.image _ _ e f s))
    (Subsingleton.elim _ d)).mp hd

theorem piece (hs : s ∈ pieces G t) : s.image f ∈ pieces G (t.image f) :=
  mem_filter.mpr ⟨mem_powerset.mpr (image_mono _ (mem_powerset.mp (mem_filter.mp hs).1)),
    h.connected (mem_filter.mp hs).2⟩

theorem allowed (hs : G.Allowed s) : G.Allowed (s.image f) := by
  intro x hx y hy he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact congrArg f (hs i hi j hj ((h.iff i j).mp he))

theorem family (hs : s ∈ G.families t) : s.image f ∈ G.families (t.image f) :=
  G.mem_families.mpr ⟨image_mono _ (G.mem_families.mp hs).1,h.allowed (G.mem_families.mp hs).2⟩

theorem marked {u : Finset X} (hs : s ∈ G.marked t u) :
    s.image f ∈ G.marked (t.image f) (u.image f) := by
  obtain ⟨he,hc,i,hi,j,hj,he'⟩ := G.mem_marked.mp hs
  exact G.mem_marked.mpr ⟨image_mono _ he,h.connected hc,_,mem_image_of_mem _ hi,
    _,mem_image_of_mem _ hj,h.edge _ _ he'⟩

theorem families (s : Finset X) : G.families (s.image f) =
    (G.families s).image (fun t => t.image f) := by
  ext t
  constructor
  · intro ht
    have h' := h.family ht
    rw [h.double] at h'
    exact mem_image.mpr ⟨_,h',h.double t⟩
  intro ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact h.family hu

end Preserves

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
