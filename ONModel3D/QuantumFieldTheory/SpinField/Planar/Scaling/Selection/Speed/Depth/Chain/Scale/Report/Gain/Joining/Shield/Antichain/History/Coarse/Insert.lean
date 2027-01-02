module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Root

/-! Project an anchored set and add the actual attached positions. The new set is still linked to the origin, even when several old sites have the same parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse

open Finset
open Critical (mem_box_norm)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open Stress.Fixed.Construction.Mesh.Root.Block
  (width index tile center tile_near index_mem tile_dist mem_move_box tile_disjoint mem_tile)
open Acceleration.Register (Geometry Packet size)
open Turn.Draw (Marked output)
open Join (Linked)
open scoped Classical

variable {H r u δ : ℝ} {m R : ℕ}
    {S T V U X Y : Finset Site} {x y : Site}
local notation "W" => (width m : ℝ)
set_option maxHeartbeats 850000

theorem linked_image (g : Geometry m H r u δ) (h : Linked H {0} U) :
    Linked H {0} (U.image (index 0 m)) := by
  intro V hv hn
  let X := U.filter fun x => index 0 m x ∈ V
  have hX : X.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hv hi)
    exact ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩
  obtain ⟨x,hx,y,hy,he⟩ := h X (filter_subset _ _) hX
  refine ⟨_,(mem_filter.mp hx).2,index 0 m y,?_,
    (tile_near (index_mem ..) (index_mem ..) (he.trans g.fits)).trans g.one⟩
  rcases mem_union.mp hy with hy|hy
  · obtain rfl := mem_singleton.mp hy
    refine mem_union_left _ (mem_singleton.mpr (mem_tile.mp ?_))
    rw [tile,mem_move_box,Stress.Fixed.Construction.Mesh.Root.Block.center]
    simp
  obtain ⟨hy,h'⟩ := mem_sdiff.mp hy
  exact mem_union_right _ (mem_sdiff.mpr
    ⟨mem_image_of_mem _ hy,fun hi => h' (mem_filter.mpr ⟨hy,hi⟩)⟩)

theorem linked_extend (h : Linked H {0} U) (hs : S ⊆ U) (h' : Linked H S V) :
    Linked H {0} (U ∪ V) := by
  intro X hx hn
  by_cases e : (X ∩ U).Nonempty
  · obtain ⟨x,hx,y,hy,he⟩ := h _ inter_subset_right e
    refine ⟨x,(mem_inter.mp hx).1,y,?_,he⟩
    rcases mem_union.mp hy with hy|hy
    · exact mem_union_left _ hy
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ hy,
      fun h => hy' (mem_inter.mpr ⟨h,hy⟩)⟩)
  have hd : ∀ x ∈ X, x ∉ U := fun x hx hu => e ⟨x,mem_inter.mpr ⟨hx,hu⟩⟩
  have hv : X ⊆ V := fun x h => (mem_union.mp (hx h)).resolve_left (hd _ h)
  obtain ⟨x,hx,y,hy,he⟩ := h' _ hv hn
  refine ⟨x,hx,y,mem_union_right _ ?_,he⟩
  rcases mem_union.mp hy with hy|hy
  · exact mem_sdiff.mpr ⟨mem_union_left _ (hs hy),fun h => hd _ h (hs hy)⟩
  exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩

def enlarged (m : ℕ) (U : Finset Site) (p : Marked) : Finset Site :=
  U.image (index 0 m) ∪ output m p.2

variable {P : Finset (Finset Site)} {p : Marked}

theorem enlarge_linked (g : Geometry m H r u δ) (h : Linked H {0} U)
    (hs : S ⊆ U) (hp : p ∈ Turn.Draw.attached m H P (S.image (index 0 m)))
    (hd : Packet H p.1) : Linked H {0} (enlarged m U p) :=
  linked_extend (linked_image g h) (image_subset_image hs) (Join.attached_linked g hp hd)

theorem enlarge_card (g : Geometry m H r u δ) (h : Linked H {0} U)
    (hd : Packet H p.1) :
    2*(enlarged m U p).card ≤ 16 + U.card + 2*size p.1 := by
  have h₀ := parent_fraction g h
  have h₁ := Join.output_bound (p:=p) g hd
  have h₂ : (enlarged m U p).card ≤ (U.image (index 0 m)).card + (output m p.2).card :=
    card_union_le ..
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse
end
