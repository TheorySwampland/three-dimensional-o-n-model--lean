module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Build

/-! Retain the original occurrence at every node of the strict
interior. This distinguishes coincident centers and keeps all
original pole assignments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
namespace Graph

variable {κ : Type} (g : Graph) (w : Atlas.Space) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)
local notation "insideAt" => Diagram.BranchInside F.protect F.ratio.val (p)

def content (j : Diagram.Chain (σ)) :=
  Interior.domain F.protect F.ratio.val (p) (.inr j)

def listing (j : Diagram.Chain (σ)) (a : Fin (g.content w F j).card) :=
  ((g.content w F j).equivFin.symm a).val

def subgraph (j : Diagram.Chain (σ)) :=
  g.select (g.index w ∘ g.listing w F j)

def printed (j : Diagram.Chain (σ)) (i : Diagram.Branch (σ)) :=
  (g.place (g.patch w j)).2 (g.index w i)

theorem lists (j : Diagram.Chain (σ)) (a : Fin (g.content w F j).card) :
    insideAt (g.listing w F j a) (.inr j) :=
  Interior.mem.mp ((g.content w F j).equivFin.symm a).property

theorem found (j : Diagram.Chain (σ)) (i : Diagram.Branch (σ)) (hi : i ∈ g.content w F j) :
    ∃ a, g.listing w F j a = i :=
  ⟨_,congrArg Subtype.val ((g.content w F j).equivFin.symm_apply_apply ⟨i,hi⟩)⟩

theorem nodes (j : Diagram.Chain (σ)) :
    Tree.nodes ((g.subgraph w F j).place (g.patch w j)) = (g.content w F j).image (g.printed w j) := by
  ext y
  rw [Tree.mem_nodes,mem_image]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,Interior.mem.mpr (g.lists w F j a),rfl⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨a,rfl⟩ := g.found w F j i hi
  exact ⟨a,rfl⟩

theorem indexing (h : Fit F) (hw : Legal F.protect F.ratio.val (g.place w).2) :
    Function.Injective (g.index w) := by
  intro i j he
  apply Tree.item_injective h.one F.ratio_ge hw
  rw [placed,placed,he]

theorem reindexing (h : Fit F) (hw : Legal F.protect F.ratio.val (g.place w).2)
    (j : Diagram.Chain (σ)) : Function.Injective (g.index w ∘ g.listing w F j) :=
  (g.indexing w F h hw).comp (Subtype.val_injective.comp (g.content w F j).equivFin.symm.injective)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
