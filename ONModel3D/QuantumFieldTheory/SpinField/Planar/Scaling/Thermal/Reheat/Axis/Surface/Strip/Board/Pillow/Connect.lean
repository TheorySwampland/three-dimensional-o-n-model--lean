module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Face
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Connect.Face
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Connect

/-! Identify each horizontal and vertical join in the thermal complement of the four holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Rect Line Label endpoint vertical horizontal Oriented)
open Strip.Board.Space
  (inside body cover idle join cylinder line_product oriented_body idle_comp
   cover_comp join_comp join_comm)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four FourIndex)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

variable (d a b c : ℕ+) {n m : ℕ}

local notation "W" => alternate d a
local notation "H" => alternate b c
local notation "D" => surface W H fourᶜ

theorem band_y (p : Fin m → (D).Signs n 1) (v : Pieces W H fourᶜ n m) (r z : Bool) :
    let U := arrangeOuter d a b c n m v
    yFace β W H fourᶜ p v (band r z) =
      join β (horizontal (U.1 r z) (!r)) (horizontal (U.2.2 r z) r) := by
  dsimp only
  have hn : ((band r z).val.1,(band r z).val.2+1) ∈ fourᶜ := by
    simpa only [band_val, corner_val, even_next] using (corner r z).property
  have hp : ((band r z).val.1,(band r z).val.2 + -1) ∈ fourᶜ := by
    simpa only [band_val, corner_val, even_prev] using (corner (!r) z).property
  calc
    _ = join β (horizontal (v (band r z)) true) (horizontal (v (corner r z)) false) := by
      rw [yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
      cases r <;> rfl
    _ = _ := by
      refine (join_comp β (turnOdd z d a) (horizontal (v (band r z)) true)
        (horizontal (v (corner r z)) false)).symm.trans ?_
      apply congrArg₂ (fun (x y : Line n m a) => join β x y)
      · funext i
        change _ = (arrangeOuter d a b c n m v).1 r z i (endpoint b (!r))
        rw [arrange_band, (even_orientation r b c).endpoint, Bool.xor_not_self]
        rfl
      · funext i
        change _ = (arrangeOuter d a b c n m v).2.2 r z i (endpoint c r)
        rw [arrange_corner, (odd_orientation r b c).endpoint, Bool.xor_self]
        rfl

theorem corner_y (p : Fin m → (D).Signs n 1) (v : Pieces W H fourᶜ n m) (s z : Bool) :
    let U := arrangeOuter d a b c n m v
    yFace β W H fourᶜ p v (corner s z) =
      join β (horizontal (U.1 (!s) z) (!s)) (horizontal (U.2.2 s z) (!s)) := by
  dsimp only
  have hn : ((corner s z).val.1,(corner s z).val.2+1) ∈ fourᶜ := by
    simpa only [band_val, corner_val, odd_next] using (band (!s) z).property
  have hp : ((corner s z).val.1,(corner s z).val.2 + -1) ∈ fourᶜ := by
    simpa only [band_val, corner_val, odd_prev] using (band s z).property
  calc
    _ = join β (horizontal (v (corner s z)) true) (horizontal (v (band (!s) z)) false) := by
      rw [yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
      let Col := {y : FourIndex // (odd z,y) ∈ fourᶜ}
      have he : (⟨(corner s z).val.2+1,hn⟩ : Col) =
          ⟨even (!s),(band (!s) z).property⟩ := Subtype.ext (odd_next s)
      let read (q : Col) : ℝ := join β (horizontal (v (corner s z)) true)
        (horizontal (v ⟨(odd z,q.val),q.property⟩) false)
      change read ⟨(corner s z).val.2+1,hn⟩ = read ⟨even (!s),(band (!s) z).property⟩
      exact congrArg read he
    _ = join β (horizontal (v (band (!s) z)) false) (horizontal (v (corner s z)) true) := join_comm β _ _
    _ = _ := by
      refine (join_comp β (turnOdd z d a) (horizontal (v (band (!s) z)) false)
        (horizontal (v (corner s z)) true)).symm.trans ?_
      apply congrArg₂ (fun (x y : Line n m a) => join β x y)
      · funext i
        change _ = (arrangeOuter d a b c n m v).1 (!s) z i (endpoint b (!s))
        rw [arrange_band, (even_orientation (!s) b c).endpoint, Bool.xor_self]
        rfl
      · funext i
        change _ = (arrangeOuter d a b c n m v).2.2 s z i (endpoint c (!s))
        rw [arrange_corner, (odd_orientation s b c).endpoint, Bool.xor_not_self]
        rfl

theorem gap_x (v : Pieces W H fourᶜ n m) (s t : Bool) :
    let U := arrangeOuter d a b c n m v
    xFace β W H fourᶜ v (gap s t) =
      join β (vertical (U.2.1 s t) (!t)) (vertical (U.2.2 s t) t) := by
  dsimp only
  have hn : ((gap s t).val.1+1,(gap s t).val.2) ∈ fourᶜ := by
    simpa only [gap_val, corner_val, even_next] using (corner s t).property
  have hp : ((gap s t).val.1 + -1,(gap s t).val.2) ∈ fourᶜ := by
    simpa only [gap_val, corner_val, even_prev] using (corner s (!t)).property
  calc
    _ = join β (vertical (v (gap s t)) true) (vertical (v (corner s t)) false) := by
      rw [xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
      cases t <;> rfl
    _ = _ := by
      refine (join_comp β (turnOdd s b c) (vertical (v (gap s t)) true)
        (vertical (v (corner s t)) false)).symm.trans ?_
      apply congrArg₂ (fun (x y : Line n m c) => join β x y)
      · funext j
        change _ = (arrangeOuter d a b c n m v).2.1 s t (endpoint d (!t)) j
        rw [arrange_gap, (even_orientation t d a).endpoint, Bool.xor_not_self]
        rfl
      · funext j
        change _ = (arrangeOuter d a b c n m v).2.2 s t (endpoint a t) j
        rw [arrange_corner, (odd_orientation t d a).endpoint, Bool.xor_self]
        rfl

theorem corner_x (v : Pieces W H fourᶜ n m) (s z : Bool) :
    let U := arrangeOuter d a b c n m v
    xFace β W H fourᶜ v (corner s z) =
      join β (vertical (U.2.1 s (!z)) (!z)) (vertical (U.2.2 s z) (!z)) := by
  dsimp only
  have hn : ((corner s z).val.1+1,(corner s z).val.2) ∈ fourᶜ := by
    simpa only [gap_val, corner_val, odd_next] using (gap s (!z)).property
  have hp : ((corner s z).val.1 + -1,(corner s z).val.2) ∈ fourᶜ := by
    simpa only [gap_val, corner_val, odd_prev] using (gap s z).property
  calc
    _ = join β (vertical (v (corner s z)) true) (vertical (v (gap s (!z))) false) := by
      rw [xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
      let Row := {x : FourIndex // (x,odd s) ∈ fourᶜ}
      have he : (⟨(corner s z).val.1+1,hn⟩ : Row) =
          ⟨even (!z),(gap s (!z)).property⟩ := Subtype.ext (odd_next z)
      let read (q : Row) : ℝ := join β (vertical (v (corner s z)) true)
        (vertical (v ⟨(q.val,odd s),q.property⟩) false)
      change read ⟨(corner s z).val.1+1,hn⟩ = read ⟨even (!z),(gap s (!z)).property⟩
      exact congrArg read he
    _ = join β (vertical (v (gap s (!z))) false) (vertical (v (corner s z)) true) := join_comm β _ _
    _ = _ := by
      refine (join_comp β (turnOdd s b c) (vertical (v (gap s (!z))) false)
        (vertical (v (corner s z)) true)).symm.trans ?_
      apply congrArg₂ (fun (x y : Line n m c) => join β x y)
      · funext j
        change _ = (arrangeOuter d a b c n m v).2.1 s (!z) (endpoint d (!z)) j
        rw [arrange_gap, (even_orientation (!z) d a).endpoint, Bool.xor_self]
        rfl
      · funext j
        change _ = (arrangeOuter d a b c n m v).2.2 s z (endpoint a (!z)) j
        rw [arrange_corner, (odd_orientation z d a).endpoint, Bool.xor_not_self]
        rfl

theorem connect_y (p : Fin m → (D).Signs n 1) (v : Pieces W H fourᶜ n m) :
    let U := arrangeOuter d a b c n m v
    (∏ r, ∏ z, yFace β W H fourᶜ p v (band r z)) *
      (∏ s, ∏ z, yFace β W H fourᶜ p v (corner s z)) =
      ∏ r, ∏ s, ∏ z, join β (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r) := by
  dsimp only
  simp_rw [band_y, corner_y]
  let U := arrangeOuter d a b c n m v
  exact prod_sides fun r s => ∏ z, join β (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r)

theorem connect_x (v : Pieces W H fourᶜ n m) :
    let U := arrangeOuter d a b c n m v
    (∏ s, ∏ t, xFace β W H fourᶜ v (gap s t)) *
      (∏ s, ∏ z, xFace β W H fourᶜ v (corner s z)) =
      ∏ s, ∏ t, ∏ z, join β (vertical (U.2.1 s t) (!z)) (vertical (U.2.2 s z) t) := by
  dsimp only
  simp_rw [gap_x, corner_x]
  rw [← Finset.prod_mul_distrib]
  let U := arrangeOuter d a b c n m v
  exact Finset.prod_congr rfl fun s _ =>
    prod_sides fun t z => join β (vertical (U.2.1 s t) (!z)) (vertical (U.2.2 s z) t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile
end
