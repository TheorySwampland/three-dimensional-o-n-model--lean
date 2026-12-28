module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Definition

/-! The split between the two shells is made once per height cell.
All projection cells of a given height retain that choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open StatisticalMechanics Stress.Fixed.Construction.Mesh.Root
open Block (center width centralBox distantBox)
open scoped Classical

variable {c v x : Site} {L q r n : ℕ}

def tag (c : Site) (L : ℕ) (v : Site) (q : ℕ) (j : Coarse q) : Bool :=
  if ∃ z ∈ rooms c L v q j, ‖z - center c L v‖ ≤ (9:ℝ)/5 * width L then false else true

theorem tag_inner {j : Coarse q} (hq : 0 < q) (hs : (q : ℝ)⁻¹ ≤ 1/10)
    (ht : tag c L v q j = false) {x : Site} (hx : x ∈ rooms c L v q j) :
    ‖x - center c L v‖ ≤ (19:ℝ)/10 * width L := by
  obtain ⟨z,hz,hd⟩ : ∃ z ∈ rooms c L v q j, ‖z - center c L v‖ ≤ (9:ℝ)/5 * width L := by
    by_contra h
    simp [tag,h] at ht
  have hh := (rooms_small hq hx hz).trans
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (width L)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by linarith only [hd,hh])

theorem tag_outer {j : Coarse q} (ht : tag c L v q j = true)
    {x : Site} (hx : x ∈ rooms c L v q j) :
    (9:ℝ)/5 * width L < ‖x - center c L v‖ := by
  by_contra! h
  have hh : ∃ z ∈ rooms c L v q j, ‖z - center c L v‖ ≤ (9:ℝ)/5 * width L := ⟨x,hx,h⟩
  simp [tag,hh] at ht

theorem inner {j : Fine q r} (hq : 0 < q) (hs : (q : ℝ)⁻¹ ≤ 1/10)
    (ht : tag c L v q (parent j) = false) : cells c L v q r j ⊆ centralBox c L v := by
  intro x hx
  rw [centralBox,Block.mem_move_box,Nat.cast_mul,Nat.cast_ofNat]
  exact (tag_inner hq hs ht (subset_room hx)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

theorem outer {j : Fine q r} (ht : tag c L v q (parent j) = true) :
    cells c L v q r j ⊆ distantBox c L v := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨Block.Band.ball_subset_domain (m := 3) (by decide)
    (cell_inside j hx),fun h => ?_⟩
  have hh := ((Block.mem_move_box ..).mp h).trans (Nat.floor_le (by positivity))
  linarith only [hh,tag_outer ht (subset_room hx),Nat.cast_nonneg (α := ℝ) (width L)]

theorem band_side (hq : 0 < q) (hs : (q : ℝ)⁻¹ ≤ 1/10)
    {b : Bool} {k : Fin n} (hk : Block.Band.main (center c L v) (width L) b k x)
    {j : Coarse q} (hx : x ∈ rooms c L v q j) : tag c L v q j = b := by
  have hm := Block.Band.main_bounds hk
  have hw := Nat.cast_nonneg (α := ℝ) (width L)
  cases b <;> cases he : tag c L v q j
  · rfl
  · norm_num [Block.Band.unit] at hm
    linarith only [tag_outer he hx,hm.2,hw]
  · norm_num [Block.Band.unit] at hm
    linarith only [tag_inner hq hs he hx,hm.1,hw]
  rfl

theorem height (c : Site) (L : ℕ) (v : Site)
    (hq : 0 < q) (hs : (q : ℝ)⁻¹ ≤ 1/10) (hb : (q : ℝ)⁻¹ ≤ Block.Band.margin n / 3) :
    Letter.Height.Test n c L v (rooms c L v q) (tag c L v q) where
  cells := rooms_disjoint ..
  cover := cover hq c L v
  small := by
    intro i x hx z hz
    refine (rooms_small hq hx hz).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
  side := fun _ _ _ hk _ hx => band_side hq hs hk hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
end
