module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Branch

/-! A strict interior carries precisely the original child relations.
Its new roots are the immediate children of the enclosing branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Network.Diagram
namespace Interior

variable {s : Shape} {A B : ℝ} {x : Data s} {π : Branch s → Item}
    {i j k : Branch s}

def domain (A B : ℝ) (x : Data s) (i : Branch s) :=
  univ.filter fun j => BranchInside A B x j i

theorem mem : j ∈ domain A B x i ↔ BranchInside A B x j i :=
  mem_filter.trans (and_iff_right (mem_univ _))

structure Copy (A B : ℝ) (x : Data s) (i : Branch s) (π : Branch s → Item) : Prop where
  one : Set.InjOn π (domain A B x i)
  relation : ∀ j ∈ domain A B x i, ∀ k ∈ domain A B x i,
    Within A B (π j) (π k) ↔ BranchInside A B x j k

variable (h : Copy A B x i π)

include h

theorem Copy.roots :
    Tree.children A B ((domain A B x i).image π) none =
      (Forest.children A B x univ (some i)).image π := by
  ext y
  rw [Tree.mem_children,mem_image,mem_image]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,hr⟩
    refine ⟨j,Forest.mem_children.mpr ⟨mem_univ _,mem_univ _,mem.mp hj,?_⟩,rfl⟩
    intro k _ hjk hki
    have hk := mem.mpr hki
    exact hr _ (mem_image_of_mem π hk) ((h.relation j hj k hk).mpr hjk)
  rintro ⟨j,hj,rfl⟩
  have hp := (Forest.mem_children.mp hj).2
  have hi := mem.mpr hp.2.1
  refine ⟨⟨j,hi,rfl⟩,?_⟩
  intro a ha hja
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
  exact hp.2.2 _ (mem_univ k) ((h.relation j hi k hk).mp hja) (mem.mp hk)

theorem Copy.children (hA : 1 < A) (hB : A^2 < B) (hj : j ∈ domain A B x i) :
    Tree.children A B ((domain A B x i).image π) (some (π j)) =
      (Forest.children A B x univ (some j)).image π := by
  have sub {k} (hk : BranchInside A B x k j) : k ∈ domain A B x i :=
    mem.mpr (hk.trans hA hB (mem.mp hj))
  ext y
  rw [Tree.mem_children,mem_image,mem_image]
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,hp⟩
    refine ⟨k,Forest.mem_children.mpr ⟨mem_univ _,mem_univ _,(h.relation k hk j hj).mp hp.2.1,?_⟩,rfl⟩
    intro a _ hka haj
    have ha := sub haj
    exact hp.2.2 _ (mem_image_of_mem π ha) ((h.relation k hk a ha).mpr hka)
      ((h.relation a ha j hj).mpr haj)
  rintro ⟨k,hk,rfl⟩
  have hp := (Forest.mem_children.mp hk).2
  have hi := sub hp.2.1
  refine ⟨⟨k,hi,rfl⟩,mem_image_of_mem π hj,(h.relation k hi j hj).mpr hp.2.1,?_⟩
  intro y hy hky hyj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact hp.2.2 _ (mem_univ a) ((h.relation k hi a ha).mp hky) ((h.relation a ha j hj).mp hyj)

end Interior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
