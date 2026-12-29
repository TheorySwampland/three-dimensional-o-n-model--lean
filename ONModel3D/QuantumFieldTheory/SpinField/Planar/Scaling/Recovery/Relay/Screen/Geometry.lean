module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Clip
import Mathlib.Tactic.NormNum

/-! On the odd-width grid, a doubled test cube meets only nearby cubes.
If it avoids both observation sets, the remaining true plane record
clips exactly as the entire plane rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open Finset StatisticalMechanics PhaseDiagram.Pressure
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open Stress.Fixed.Construction.Mesh.Root.Block (center width index mem_ball ball)
open Recovery.Block
open Recovery.Block.Screen (region Separates)

variable {o : Site} {r n M L k : ℕ} {P Z A B D V : Finset Site}

private theorem nearby (o : Site) (r : ℕ) (P : Finset Site) (c : Site) :
    ((Cover.grid o r P).filter fun a =>
      ¬ Disjoint (move c (box r)) (move a (box (2*r)))).card ≤ 27 := by
  let I := move (index o r c) (box 1)
  have hs : ((Cover.grid o r P).filter fun a =>
      ¬ Disjoint (move c (box r)) (move a (box (2*r)))) ⊆ I.image (center o r) := by
    intro a ha
    obtain ⟨hb,hc⟩ := mem_filter.mp ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp hc
    have ht : c ∈ ball o r i 1 := Cover.add hz (Cover.reverse hy) (by unfold width; omega)
    exact mem_image_of_mem _ (Cover.reverse (mem_ball.mp ht))
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [show I = move (index o r c) (box 1) from rfl,move,card_map,box_card]
  norm_num

private theorem clipped {c : Site} {U : Finset Site} (hu : U ⊆ Cover.grid o r P) :
    ∃ K : Finset (Site × Site), K.card ≤ 27 ∧
      region U r ∩ move c (box (2*r)) = K.biUnion rect := by
  let J := U.filter fun a => ¬ Disjoint (move c (box r)) (move a (box (2*r)))
  refine ⟨J.image (Cover.clip c (2*r) r),card_image_le.trans ?_,?_⟩
  · exact (card_le_card (filter_subset_filter _ hu)).trans (nearby o r P c)
  rw [image_biUnion]
  ext x
  rw [region,mem_inter,mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨⟨a,ha,hx⟩,hc⟩
    exact ⟨a,mem_filter.mpr ⟨ha,Cover.exchange hx hc⟩,
      (Cover.clip_rect c (2*r) r a).symm ▸ mem_inter.mpr ⟨hx,hc⟩⟩
  rintro ⟨a,ha,hx⟩
  rw [Cover.clip_rect,mem_inter] at hx
  exact ⟨⟨a,(mem_filter.mp ha).1,hx.1⟩,hx.2⟩

theorem rectangular_grid (hZ : ∀ c ∈ Cover.grid o r P,
    ∃ e : Site × Site, Z ∩ move c (box (2*r)) = rect e) :
    Rectangular (Cover.grid o r P) r Z := by
  intro c hc U hu
  obtain ⟨K,hK,h⟩ := clipped (c := c) hu
  obtain ⟨e,he⟩ := hZ c hc
  refine ⟨insert e K,(card_insert_le _ _).trans (by omega),?_⟩
  rw [union_inter_distrib_right,biUnion_insert,he,h]

private theorem rect_inter (e f : Site × Site) :
    rect e ∩ rect f =
      rect (fun i => max (e.1 i) (f.1 i),fun i => min (e.2 i) (f.2 i)) := by
  ext x
  simp only [mem_inter,mem_rect,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨he,hf⟩ i
    exact ⟨⟨(he i).1,(hf i).1⟩,⟨(he i).2,(hf i).2⟩⟩
  intro h
  exact ⟨fun i => ⟨(h i).1.1,(h i).2.1⟩,fun i => ⟨(h i).1.2,(h i).2.2⟩⟩

theorem plane_rectangular (e : Site × Site)
    (hs : Disjoint (region (Cover.grid o r P) (2*r)) (A ∪ B)) :
    Rectangular (Cover.grid o r P) r (rect e \ (A ∪ B)) := by
  apply rectangular_grid
  intro c hc
  have hc' : move c (box (2*r)) ⊆ region (Cover.grid o r P) (2*r) :=
    fun _ hx => mem_biUnion.mpr ⟨c,hc,hx⟩
  have he : (rect e \ (A ∪ B)) ∩ move c (box (2*r)) = rect e ∩ move c (box (2*r)) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun ⟨⟨h,_⟩,hx⟩ => ⟨h,hx⟩,
      fun ⟨h,hx⟩ => ⟨⟨h,disjoint_left.mp hs (hc' hx)⟩,hx⟩⟩
  rw [he,Cover.cube_rect,rect_inter]
  exact ⟨_,rfl⟩

theorem grid (e : Site × Site)
    (hP : neighborhood D \ D ⊆ move o (box ((M+2)*n))) (hl : n ≤ L*r)
    (hV : ∀ x ∈ neighborhood D \ D, move x (box (3*r)) ⊆ V)
    (hs : Disjoint V (A ∪ B))
    (hD : (A ⊆ D ∧ Disjoint D B) ∨ (B ⊆ D ∧ Disjoint D A)) :
    ∃ T : Finset Site, T.card ≤ Cover.count M L ∧ Separates T r A B D ∧
      region T (2*r) ⊆ V ∧ Rectangular T r (rect e \ (A ∪ B)) := by
  let P := neighborhood D \ D
  let T := Cover.grid o r P
  have hsub : region T (2*r) ⊆ V := by
    intro x hx
    obtain ⟨c,hc,hx'⟩ := mem_biUnion.mp hx
    exact Cover.grid_inside o hV c hc hx'
  refine ⟨T,Cover.grid_card hP hl,
    ⟨Cover.grid_cover o r P, (hs.mono_left hsub).mono_right subset_union_right, hD⟩,hsub,?_⟩
  exact plane_rectangular e (hs.mono_left hsub)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
