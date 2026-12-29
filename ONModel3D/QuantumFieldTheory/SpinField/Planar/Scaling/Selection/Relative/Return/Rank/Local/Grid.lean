module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Local.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Clip
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import Mathlib.Tactic.Linarith

/-! Around a grid center, at most 27 smaller tiles intersect the
doubled cube. This bound applies to every prefix of the cover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Mesh.Root.Block (center width index norm_discrete center_dist)
open Stiffness.Walk (mem_ball)
open Recovery.Block.Cover (grid)
open scoped Classical

def tileUnion (T : Finset Site) (r : ℕ) : Finset Site :=
  T.biUnion fun c => move c (box r)

theorem tileUnion_insert (T : Finset Site) (c : Site) (r : ℕ) :
    tileUnion (insert c T) r = tileUnion T r ∪ move c (box r) := by
  rw [tileUnion,tileUnion,biUnion_insert,union_comm]

theorem grid_witness {o : Site} {P : Finset Site} {r : ℕ} {c : Site}
    (hc : c ∈ grid o r P) : ∃ x ∈ P, dist c x ≤ r := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have h := Stress.Fixed.Construction.Mesh.Root.Block.index_mem o r x
  exact ⟨x,hx,by rw [dist_comm]; exact mem_ball.mp h⟩

private theorem grid_near {o : Site} {P : Finset Site} {c : Site} {r : ℕ}
    (hc : c ∈ grid o r P) (S : Finset Site) (hS : S ⊆ grid o r P) :
    (S.filter fun a => ¬ Disjoint (move a (box r)) (move c (box (2*r)))).card ≤ 27 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  let D := move j (box 1)
  have hD : (S.filter fun a => ¬ Disjoint (move a (box r))
      (move (center o r j) (box (2*r)))) ⊆ D.image (center o r) := by
    intro a ha
    obtain ⟨ha,hcross⟩ := mem_filter.mp ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hS ha)
    obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp hcross
    have h : dist (center o r i) (center o r j) ≤ (3:ℝ)*r := by
      have h₁ := mem_ball.mp hy
      have h₂ := mem_ball.mp hz
      have h₃ := dist_triangle (center o r i) y (center o r j)
      rw [dist_comm (center o r i) y] at h₃
      push_cast at h₂
      linarith
    rw [center_dist] at h
    have hp : (0:ℝ) ≤ width r := Nat.cast_nonneg _
    have hw : (width r:ℝ) = 2*r+1 := by simp [width]
    have hi : ‖i-j‖ ≤ ((1:ℕ):ℝ) := by
      apply norm_discrete (m := 1)
      apply lt_of_mul_lt_mul_left _ hp
      simp only [Nat.cast_one]
      linarith only [h,hw,Nat.cast_nonneg (α := ℝ) r]
    apply mem_image_of_mem
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact hi)
  apply (card_le_card hD).trans (card_image_le.trans ?_)
  rw [show D = move j (box 1) from rfl,move,card_map,PhaseDiagram.Pressure.box_card]
  norm_num

theorem grid_clipped {o : Site} {P : Finset Site} {c : Site} {r : ℕ}
    (hc : c ∈ grid o r P) (S : Finset Site) (hS : S ⊆ grid o r P) :
    RectCover (tileUnion S r ∩ move c (box (2*r))) 27 := by
  let D := S.filter fun a => ¬ Disjoint (move a (box r)) (move c (box (2*r)))
  refine ⟨D.image (Recovery.Block.Cover.clip c (2*r) r),
    card_image_le.trans (grid_near hc S hS),?_⟩
  rw [image_biUnion]
  ext x
  simp only [tileUnion,mem_inter,mem_biUnion,Recovery.Block.Cover.clip_rect]
  constructor
  · rintro ⟨⟨a,ha,hxa⟩,hxc⟩
    have h := not_disjoint_iff.mpr ⟨x,hxa,hxc⟩
    exact ⟨a,mem_filter.mpr ⟨ha,h⟩,⟨hxa,hxc⟩⟩
  · rintro ⟨a,ha,hxa,hxc⟩
    exact ⟨⟨a,(mem_filter.mp ha).1,hxa⟩,hxc⟩

theorem wall_prefix {o : Site} {P J : Finset Site} {c : Site} {r R : ℕ}
    (hc : c ∈ grid o r P) (S : Finset Site) (hS : S ⊆ grid o r P)
    (hR : 1 ≤ R) (hJ : RectCover J 6) :
    RectCover ((J ∪ (wall o R ∩ tileUnion S r)) ∩ move c (box (2*r))) 343 := by
  rw [union_inter_distrib_right,inter_assoc]
  have h₁ := hJ.inter (RectCover.cube c (2*r))
  have h₂ := (wall_rectangles o hR).inter (grid_clipped hc S hS)
  obtain ⟨K,hK,h⟩ := h₁.union h₂
  exact ⟨K,hK.trans (by decide),h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
