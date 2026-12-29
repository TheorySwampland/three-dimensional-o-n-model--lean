module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Connect.Face

/-! All joins in the complement of the four holes, grouped by axis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal.Pillow (alternate four)
open Space

private theorem prod_sides {M : Type} [CommMonoid M] (f : Bool → Bool → M) :
    (∏ r, f r r) * (∏ s, f (!s) s) = ∏ r, ∏ s, f r s := by
  simp only [Fintype.prod_bool, Bool.not_true, Bool.not_false]
  ac_rfl

variable (d a b c : ℕ+) {n m : ℕ}

local notation "W" => alternate d a
local notation "H" => alternate b c
local notation "D" => surface W H fourᶜ

theorem connect_y (p : Fin m → (D).Signs n 1) (v : Pieces W H fourᶜ n m) :
    let U := arrangeOuter d a b c n m v
    (∏ r, ∏ z, yFace W H fourᶜ p v (band r z)) *
      (∏ s, ∏ z, yFace W H fourᶜ p v (corner s z)) =
      ∏ r, ∏ s, ∏ z, join (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r) := by
  dsimp only
  simp_rw [band_y, corner_y]
  let U := arrangeOuter d a b c n m v
  exact prod_sides fun r s => ∏ z, join (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r)

theorem connect_x (v : Pieces W H fourᶜ n m) :
    let U := arrangeOuter d a b c n m v
    (∏ s, ∏ t, xFace W H fourᶜ v (gap s t)) *
      (∏ s, ∏ z, xFace W H fourᶜ v (corner s z)) =
      ∏ s, ∏ t, ∏ z, join (vertical (U.2.1 s t) (!z)) (vertical (U.2.2 s z) t) := by
  dsimp only
  simp_rw [gap_x, corner_x]
  rw [← Finset.prod_mul_distrib]
  let U := arrangeOuter d a b c n m v
  exact Finset.prod_congr rfl fun s _ =>
    prod_sides fun t z => join (vertical (U.2.1 s t) (!z)) (vertical (U.2.2 s z) t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
