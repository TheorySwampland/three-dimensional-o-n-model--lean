module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Tile
import Mathlib.Tactic.Linarith

/-! Integer rectangles for a closed cubical wall and the strictly
interior part of the observed coordinate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset StatisticalMechanics
open Critical (mem_box_norm)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open Stress.Fixed.Construction.Mesh.Root.Block (norm_discrete)
open Recovery.Block.Cover (mem_cube cube_rect)
open scoped Classical

def RectCover (S : Finset Site) (m : ℕ) : Prop :=
  ∃ K : Finset (Site × Site), K.card ≤ m ∧ S = K.biUnion rect

namespace RectCover

theorem single (e : Site × Site) : RectCover (rect e) 1 :=
  ⟨{e}, by simp, by simp⟩

theorem cube (c : Site) (r : ℕ) : RectCover (move c (box r)) 1 := by
  rw [cube_rect]
  exact single _

theorem union {S T : Finset Site} {m n : ℕ}
    (hs : RectCover S m) (ht : RectCover T n) : RectCover (S ∪ T) (m+n) := by
  obtain ⟨K,hK,rfl⟩ := hs
  obtain ⟨L,hL,rfl⟩ := ht
  exact ⟨K ∪ L, (card_union_le _ _).trans (Nat.add_le_add hK hL), union_biUnion.symm⟩

private def clip (e f : Site × Site) : Site × Site :=
  (fun i => max (e.1 i) (f.1 i),fun i => min (e.2 i) (f.2 i))

private theorem clip_rect (e f : Site × Site) : rect (clip e f) = rect e ∩ rect f := by
  ext x
  simp only [clip, mem_inter, mem_rect, max_le_iff, le_min_iff]
  constructor
  · intro h
    exact ⟨fun i => ⟨(h i).1.1,(h i).2.1⟩,fun i => ⟨(h i).1.2,(h i).2.2⟩⟩
  · rintro ⟨he,hf⟩ i
    exact ⟨⟨(he i).1,(hf i).1⟩,⟨(he i).2,(hf i).2⟩⟩

theorem inter {S T : Finset Site} {m n : ℕ}
    (hs : RectCover S m) (ht : RectCover T n) : RectCover (S ∩ T) (m*n) := by
  obtain ⟨K,hK,rfl⟩ := hs
  obtain ⟨L,hL,rfl⟩ := ht
  classical
  refine ⟨(K ×ˢ L).image fun e => clip e.1 e.2,
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hK hL),?_⟩
  rw [image_biUnion]
  ext x
  simp only [mem_inter,mem_biUnion,Finset.mem_product,clip_rect]
  constructor
  · rintro ⟨⟨e,he,hxe⟩,⟨f,hf,hxf⟩⟩
    exact ⟨(e,f),⟨he,hf⟩,⟨hxe,hxf⟩⟩
  · rintro ⟨⟨e,f⟩,⟨he,hf⟩,⟨hxe,hxf⟩⟩
    exact ⟨⟨e,he,hxe⟩,⟨f,hf,hxf⟩⟩

end RectCover

theorem dist_lt_radius {x o : Site} {r : ℕ} (hr : 1 ≤ r) :
    dist x o < r ↔ x ∈ move o (box (r-1)) := by
  rw [dist_eq_norm, Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box]
  have h : ((r-1 : ℕ) : ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub hr,Nat.cast_one]
  constructor
  · intro hx
    apply norm_discrete
    linarith only [hx,h]
  · intro hx
    linarith only [hx,h]

private def outsideFace (o : Site) (a b : ℕ) (p : Fin 3 × Bool) : Site × Site :=
  (fun i => if i = p.1 ∧ p.2 = true then max (o i - b) (o i + a) else o i - b,
   fun i => if i = p.1 ∧ p.2 = false then min (o i + b) (o i - a) else o i + b)

private theorem mem_outsideFace {o x : Site} {a b : ℕ} {i : Fin 3} {s : Bool} :
    x ∈ rect (outsideFace o a b (i,s)) ↔
      x ∈ move o (box b) ∧ (if s then o i + (a:ℤ) ≤ x i else x i ≤ o i - (a:ℤ)) := by
  rw [mem_rect,mem_cube]
  cases s <;> simp only [outsideFace, Bool.false_eq_true, Bool.true_eq_false,
    and_false, and_true, ite_true, ite_false]
  · constructor
    · intro h
      exact ⟨fun j => ⟨(h j).1, by
        by_cases hj : j = i
        · subst j
          exact (le_min_iff.mp (by simpa only [ite_true] using (h i).2)).1
        · simpa only [hj,ite_false] using (h j).2⟩,
        (le_min_iff.mp (by simpa only [ite_true] using (h i).2)).2⟩
    · rintro ⟨h,hi⟩ j
      refine ⟨(h j).1,?_⟩
      by_cases hj : j = i
      · subst j
        simp only [ite_true,le_min_iff]
        exact ⟨(h i).2,hi⟩
      · simpa only [hj,ite_false] using (h j).2
  · constructor
    · intro h
      exact ⟨fun j => ⟨by
        by_cases hj : j = i
        · subst j
          exact (max_le_iff.mp (by simpa only [ite_true] using (h i).1)).1
        · simpa only [hj,ite_false] using (h j).1, (h j).2⟩,
        (max_le_iff.mp (by simpa only [ite_true] using (h i).1)).2⟩
    · rintro ⟨h,hi⟩ j
      refine ⟨?_,(h j).2⟩
      by_cases hj : j = i
      · subst j
        simp only [ite_true,max_le_iff]
        exact ⟨(h i).1,hi⟩
      · simpa only [hj,ite_false] using (h j).1

theorem band_rectangles (o : Site) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    RectCover (move o (box b) \ move o (box (a-1))) 6 := by
  classical
  refine ⟨univ.image (outsideFace o a b), card_image_le.trans (by norm_num),?_⟩
  rw [image_biUnion]
  ext x
  simp only [mem_sdiff,mem_biUnion,mem_univ,true_and,Prod.exists,mem_outsideFace]
  rw [mem_cube (r := a-1)]
  simp only [not_forall,not_and_or,not_le]
  constructor
  · rintro ⟨hx,i,hi⟩
    rcases hi with hi | hi
    · refine ⟨i,false,hx,?_⟩
      change x i ≤ o i - (a:ℤ)
      omega
    · refine ⟨i,true,hx,?_⟩
      change o i + (a:ℤ) ≤ x i
      omega
  · rintro ⟨i,s,hx,hi⟩
    refine ⟨hx,i,?_⟩
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem wall_rectangles (o : Site) {r : ℕ} (hr : 1 ≤ r) : RectCover (wall o r) 6 := by
  have h : wall o r = move o (box r) \ move o (box (r-1)) := by
    ext x
    rw [mem_wall,mem_sdiff,← dist_lt_radius hr,
      Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,← dist_eq_norm,not_lt]
    exact ⟨fun h => ⟨h.le,h.ge⟩,fun h => le_antisymm h.1 h.2⟩
  rw [h]
  exact band_rectangles o hr r

def planeRecord (o : Site) (t : ℕ) : Finset Site :=
  (zone o t).filter fun x => x 0 = 0 ∧ (8:ℝ)*t < dist x o ∧ dist x o < 24*t

theorem planeRecord_subset (o : Site) (t : ℕ) : planeRecord o t ⊆ zone o t :=
  filter_subset _ _

theorem planeRecord_rectangles (o : Site) {t : ℕ} (ht : 1 ≤ t) :
    RectCover (planeRecord o t) 6 := by
  let b := 24*t-1
  let e : Site × Site :=
    (fun i => if i = 0 then 0 else o i - b, fun i => if i = 0 then 0 else o i + b)
  have h : planeRecord o t = (move o (box b) \ move o (box (8*t))) ∩ rect e := by
    ext x
    simp only [planeRecord,mem_filter,mem_zone,mem_inter,mem_sdiff,e,mem_rect]
    have h₁ := dist_lt_radius (x := x) (o := o) (r := 24*t) (by omega)
    have h₂ := dist_lt_radius (x := x) (o := o) (r := 8*t+1) (by omega)
    have h₃ : (¬ x ∈ move o (box (8*t))) ↔ (8:ℝ)*t < dist x o := by
      rw [show 8*t = (8*t+1)-1 by omega, ← h₂, not_lt]
      constructor
      · intro hd
        push_cast at hd
        linarith
      · intro hd
        have hd' : ¬ dist x o < (8*t+1:ℕ) := by
          intro hlt
          have hh : x ∈ move o (box (8*t)) := by simpa only [Nat.add_sub_cancel] using h₂.mp hlt
          rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box, ← dist_eq_norm] at hh
          push_cast at hh
          linarith
        exact le_of_not_gt hd'
    rw [h₃]
    constructor
    · rintro ⟨_,hzero,hLow,hHigh⟩
      have hx : x ∈ move o (box b) := h₁.mp (by push_cast; exact hHigh)
      refine ⟨⟨hx,hLow⟩,fun i => ?_⟩
      by_cases hi : i = 0
      · subst i
        simp [hzero]
      · simpa only [hi,ite_false] using mem_cube.mp hx i
    · rintro ⟨⟨hx,hLow⟩,hp⟩
      have hHigh := h₁.mpr hx
      push_cast at hHigh
      have hzero : x 0 = 0 := by simpa using le_antisymm (hp 0).2 (hp 0).1
      exact ⟨⟨hLow.le,hHigh.le⟩,hzero,hLow,hHigh⟩
  rw [h]
  exact (by
    simpa only [Nat.add_sub_cancel, Nat.mul_one] using
      (band_rectangles o (a := 8*t+1) (by omega) b).inter (RectCover.single e))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
