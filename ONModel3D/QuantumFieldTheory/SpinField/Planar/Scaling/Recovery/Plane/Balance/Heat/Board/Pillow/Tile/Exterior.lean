module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Connect
import Mathlib.Tactic.Ring

/-! Reassemble the twelve complementary pieces. The active matrix
is a true sum over the three grids, with four joins in each gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Space Optimize
open Pressure.Thermal.Pillow (alternate four)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {n m : ℕ} [NeZero m] (d a b c : ℕ+)
local notation "W" => alternate d a
local notation "H" => alternate b c

private theorem split_outer (f : ↥(fourᶜ) → ℝ) :
    (∏ i, f i) = (∏ r, ∏ z, f (band r z)) * (∏ s, ∏ t, f (gap s t)) *
      (∏ s, ∏ z, f (corner s z)) := by
  rw [← outer.prod_comp,Fintype.prod_sum_type,Fintype.prod_sum_type,mul_assoc]
  simp only [Fintype.prod_prod_type,outer_band,outer_gap,outer_corner]

private theorem splitting (p : Fin m → (surface W H fourᶜ).Signs n 1)
    (v : Pieces W H fourᶜ n m) :
    (∏ i, weight W H fourᶜ p v i) =
      (∏ r, ∏ z, body (v (band r z)) * xFace W H fourᶜ v (band r z)) *
      (∏ s, ∏ t, body (v (gap s t))) * (∏ s, ∏ z, body (v (corner s z))) *
      ((∏ s, ∏ t, xFace W H fourᶜ v (gap s t)) * (∏ s, ∏ z, xFace W H fourᶜ v (corner s z))) *
      (∏ s, ∏ t, yFace W H fourᶜ p v (gap s t)) *
      ((∏ r, ∏ z, yFace W H fourᶜ p v (band r z)) *
        (∏ s, ∏ z, yFace W H fourᶜ p v (corner s z))) := by
  rw [split_outer]
  simp only [weight,Finset.prod_mul_distrib]
  ring

theorem product_outer (p : Fin m → (surface W H fourᶜ).Signs n 1)
    (v : Pieces W H fourᶜ n m) :
    (∏ i, weight W H fourᶜ p v i) =
      exterior (outerMark d a b c p) (arrangeOuter d a b c n m v) := by
  rw [splitting,connect_y,connect_x]
  simp only [band_cylinder,gap_faces,gap_body,corner_body,exterior,belt,opening,
    Finset.prod_mul_distrib]
  ring

theorem sum_outer (p : Fin m → (surface W H fourᶜ).Signs n 1) :
    (∑ u, (surface W H fourᶜ).columns n m p u) =
      ∑ U : Outer n m d a b c, exterior (outerMark d a b c p) U := by
  let e := (pieces W H fourᶜ).trans (arrangeOuter d a b c n m)
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun u _ =>
    (columns_eq W H fourᶜ p u).trans (product_outer d a b c p _)

omit [NeZero m] in
theorem outer_entry (L g : ℕ) [NeZero (2*L+2*g)] (u v : G (Active d L n)) :
    let e := outerLabels d a b c L n
    let D := surface W H fourᶜ
    (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e) u v =
      ∑ U : Outer n (2*L+2*g) d a b c, exterior (marks L g u v) U := by
  intro e D
  rw [relabelled D L g e u v,sum_outer]
  have he : outerMark d a b c
      (Time.loop L g (fun j => (e u.1 j,e v.1 j)) (fun j => (e u.2 j,e v.2 j))) =
      marks L g u v := by
    funext s r t i k
    exact outside_mark d a b c L g n u.1 u.2 v.1 v.2 s r t i k
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
