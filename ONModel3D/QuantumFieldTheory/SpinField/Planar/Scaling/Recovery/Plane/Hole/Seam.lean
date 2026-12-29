module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Seam.Coordinate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The part of the plane outside the four holes is covered by the
enlarged central rectangle, the far exterior and two horizontal strips.
The same cover applies to the original lattice at each physical spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Seam

open Critical Finset Set UniqueCFT.Entropy
open Footprint (planeLift)
open Scaling.Equator.Plane (place)
open Rectangle (Side lower upper shift point hole mem_inset_rectangle)

/-- The rectangle obtained by extending the original sides by twice δ. -/
def inner (u v : ℂ) (δ : ℝ) : Set ℂ :=
  Local.rectangle (shift u (-(2*δ))) (shift v (2*δ))

/-- The exterior of the closed square of radius M−1. -/
def far (M : ℝ) : Set ℂ :=
  (Local.rectangle ⟨-(M-1), -(M-1)⟩ ⟨M-1,M-1⟩)ᶜ

/-- The horizontal strip of width 4w centered at the given height. -/
def strip (y w : ℝ) : Set ℂ := {z | |z.im-y| ≤ 2*w}

theorem strip_height {y w : ℝ} {z t : ℂ} (hz : z ∈ strip y w) (ht : t ∈ strip y w) :
    |z.im-t.im| ≤ 4*w := by
  obtain ⟨hzl,hzu⟩ := abs_le.mp (show |z.im-y| ≤ 2*w from hz)
  obtain ⟨htl,htu⟩ := abs_le.mp (show |t.im-y| ≤ 2*w from ht)
  exact abs_le.mpr ⟨by linarith only [hzl,htu], by linarith only [htl,hzu]⟩

/-- Cover of the plane after deleting the four inset rectangles. -/
def cover (u v : ℂ) (δ M w : ℝ) : Set ℂ :=
  inner u v δ ∪ far M ∪ (strip (u.im-δ) w ∪ strip (v.im+δ) w)

/-- Points outside the cover lie in one of the inset pieces. -/
theorem exists_piece {u v z : ℂ} {δ M w : ℝ}
    (hw : 0 ≤ w) (hδ : w ≤ δ) (hM : w ≤ 1)
    (hz : z ∉ cover u v δ M w) :
    ∃ j : Side, z ∈ Local.rectangle (shift (lower u v δ M j) w)
      (shift (upper u v δ M j) (-w)) := by
  have hfar : z ∈ Local.rectangle ⟨-(M-1),-(M-1)⟩ ⟨M-1,M-1⟩ := by
    by_contra h
    exact hz (Or.inl (Or.inr h))
  have hx : |z.re| ≤ M-1 := abs_le.mpr hfar.1
  have hy : |z.im| ≤ M-1 := abs_le.mpr hfar.2
  have hB : ¬ ((u.re-2*δ ≤ z.re ∧ z.re ≤ v.re+2*δ) ∧
      (u.im-2*δ ≤ z.im ∧ z.im ≤ v.im+2*δ)) := by
    intro h
    exact hz (Or.inl (Or.inl (by
      simpa only [inner, Local.rectangle, Set.mem_ofPred_eq, Set.mem_Icc, shift, sub_eq_add_neg]
        using h)))
  have hl : 2*w < |z.im-(u.im-δ)| := lt_of_not_ge fun h => hz (Or.inr (Or.inl h))
  have hh : 2*w < |z.im-(v.im+δ)| := lt_of_not_ge fun h => hz (Or.inr (Or.inr h))
  rcases coordinate hw hδ hM hx hy hB hl hh with h | h | h | h
  · exact ⟨.top, by simpa [Local.rectangle, lower, upper, shift, sub_eq_add_neg] using h⟩
  · exact ⟨.bottom, by simpa [Local.rectangle, lower, upper, shift, sub_eq_add_neg] using h⟩
  · exact ⟨.left, by simpa [Local.rectangle, lower, upper, shift, sub_eq_add_neg] using h⟩
  · exact ⟨.right, by simpa [Local.rectangle, lower, upper, shift, sub_eq_add_neg] using h⟩

theorem complement_subset {u v : ℂ} {δ M w : ℝ}
    (hw : 0 ≤ w) (hδ : w ≤ δ) (hM : w ≤ 1) :
    (⋃ s : Side, Local.rectangle (shift (lower u v δ M s) w)
      (shift (upper u v δ M s) (-w)))ᶜ ⊆ cover u v δ M w := by
  intro z hz
  by_contra h
  obtain ⟨s,hs⟩ := exists_piece hw hδ hM h
  exact hz (Set.mem_iUnion.mpr ⟨s,hs⟩)

/-- A site outside the union of the actual lattice holes has its
physical planar position in the cover. -/
theorem point_of_not_mem {r : ℕ → ℝ} {u v : ℂ} {δ M w : ℝ}
    (hw : 0 ≤ w) (hδ : w ≤ δ) (hM : w ≤ 1)
    {i : ℕ} (hr : 0 < r i) {j : Sweep.Site}
    (hj : j ∉ Layer.holes (hole r u v δ M w) univ i) :
    point (r i) j ∈ cover u v δ M w := by
  by_contra hn
  obtain ⟨s, hs⟩ := exists_piece hw hδ hM hn
  exact hj (mem_biUnion.mpr ⟨s, mem_univ s, (mem_inset_rectangle hr).mpr hs⟩)

/-- The covering region pulled back to an actual spatial lattice. -/
def lattice (a : ℕ → Spacing) (u v : ℂ) (δ M w : ℝ) (i : ℕ) : Set Site :=
  location (a i) ⁻¹' (planeLift '' cover u v δ M w)

/-- Original-lattice containment in the form required by exterior
prediction on the coupled spin configurations. -/
theorem place_of_not_mem (a : ℕ → Spacing) {u v : ℂ} {δ M w : ℝ}
    (hw : 0 ≤ w) (hδ : w ≤ δ) (hM : w ≤ 1) (i : ℕ) (j : Sweep.Site)
    (hj : j ∉ Layer.holes (hole (fun k => (a k).val⁻¹) u v δ M w) univ i) :
    place j ∈ lattice a u v δ M w i := by
  refine ⟨point (a i).val⁻¹ j, point_of_not_mem hw hδ hM (inv_pos.mpr (a i).property) hj, ?_⟩
  funext k
  fin_cases k <;> simp [planeLift, point, location, place, div_inv_eq_mul, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Seam
end
