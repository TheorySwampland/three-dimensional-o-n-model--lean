module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Arrange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Orientation

/-! Individual joins between the corner pieces and their retained neighbours. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal.Pillow (FourIndex alternate four)
open Space

private theorem even_next (i : Bool) : even i + 1 = odd i := by cases i <;> decide

private theorem even_prev (i : Bool) : even i + -1 = odd (!i) := by cases i <;> decide

private theorem odd_next (i : Bool) : odd i + 1 = even (!i) := by cases i <;> decide

private theorem odd_prev (i : Bool) : odd i + -1 = even i := by cases i <;> decide

private theorem even_orientation (i : Bool) (d a : ℕ+) : Oriented i (turn i d a) :=
  turn_val i d a

private theorem odd_orientation (i : Bool) (d a : ℕ+) : Oriented i (turnOdd i d a) :=
  turnOdd_val i d a

variable (d a b c : ℕ+) {n m : ℕ}

local notation "W" => alternate d a
local notation "H" => alternate b c
local notation "D" => surface W H fourᶜ

theorem band_y (p : Fin m → (D).Signs n 1) (v : Pieces W H fourᶜ n m) (r z : Bool) :
    let U := arrangeOuter d a b c n m v
    yFace W H fourᶜ p v (band r z) =
      join (horizontal (U.1 r z) (!r)) (horizontal (U.2.2 r z) r) := by
  dsimp only
  have hn : ((band r z).val.1,(band r z).val.2+1) ∈ fourᶜ := by
    simpa only [band_val, corner_val, even_next] using (corner r z).property
  have hp : ((band r z).val.1,(band r z).val.2 + -1) ∈ fourᶜ := by
    simpa only [band_val, corner_val, even_prev] using (corner (!r) z).property
  calc
    _ = join (horizontal (v (band r z)) true) (horizontal (v (corner r z)) false) := by
      rw [yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
      cases r <;> rfl
    _ = _ := by
      refine (join_comp (turnOdd z d a) (horizontal (v (band r z)) true)
        (horizontal (v (corner r z)) false)).symm.trans ?_
      apply congrArg₂ (fun (x y : Line n m a) => join x y)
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
    yFace W H fourᶜ p v (corner s z) =
      join (horizontal (U.1 (!s) z) (!s)) (horizontal (U.2.2 s z) (!s)) := by
  dsimp only
  have hn : ((corner s z).val.1,(corner s z).val.2+1) ∈ fourᶜ := by
    simpa only [band_val, corner_val, odd_next] using (band (!s) z).property
  have hp : ((corner s z).val.1,(corner s z).val.2 + -1) ∈ fourᶜ := by
    simpa only [band_val, corner_val, odd_prev] using (band s z).property
  calc
    _ = join (horizontal (v (corner s z)) true) (horizontal (v (band (!s) z)) false) := by
      rw [yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
      let Col := {y : FourIndex // (odd z,y) ∈ fourᶜ}
      have he : (⟨(corner s z).val.2+1,hn⟩ : Col) =
          ⟨even (!s),(band (!s) z).property⟩ := Subtype.ext (odd_next s)
      let read (q : Col) : ℝ := join (horizontal (v (corner s z)) true)
        (horizontal (v ⟨(odd z,q.val),q.property⟩) false)
      change read ⟨(corner s z).val.2+1,hn⟩ = read ⟨even (!s),(band (!s) z).property⟩
      exact congrArg read he
    _ = join (horizontal (v (band (!s) z)) false) (horizontal (v (corner s z)) true) := join_comm _ _
    _ = _ := by
      refine (join_comp (turnOdd z d a) (horizontal (v (band (!s) z)) false)
        (horizontal (v (corner s z)) true)).symm.trans ?_
      apply congrArg₂ (fun (x y : Line n m a) => join x y)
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
    xFace W H fourᶜ v (gap s t) =
      join (vertical (U.2.1 s t) (!t)) (vertical (U.2.2 s t) t) := by
  dsimp only
  have hn : ((gap s t).val.1+1,(gap s t).val.2) ∈ fourᶜ := by
    simpa only [gap_val, corner_val, even_next] using (corner s t).property
  have hp : ((gap s t).val.1 + -1,(gap s t).val.2) ∈ fourᶜ := by
    simpa only [gap_val, corner_val, even_prev] using (corner s (!t)).property
  calc
    _ = join (vertical (v (gap s t)) true) (vertical (v (corner s t)) false) := by
      rw [xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
      cases t <;> rfl
    _ = _ := by
      refine (join_comp (turnOdd s b c) (vertical (v (gap s t)) true)
        (vertical (v (corner s t)) false)).symm.trans ?_
      apply congrArg₂ (fun (x y : Line n m c) => join x y)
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
    xFace W H fourᶜ v (corner s z) =
      join (vertical (U.2.1 s (!z)) (!z)) (vertical (U.2.2 s z) (!z)) := by
  dsimp only
  have hn : ((corner s z).val.1+1,(corner s z).val.2) ∈ fourᶜ := by
    simpa only [gap_val, corner_val, odd_next] using (gap s (!z)).property
  have hp : ((corner s z).val.1 + -1,(corner s z).val.2) ∈ fourᶜ := by
    simpa only [gap_val, corner_val, odd_prev] using (gap s z).property
  calc
    _ = join (vertical (v (corner s z)) true) (vertical (v (gap s (!z))) false) := by
      rw [xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
      let Row := {x : FourIndex // (x,odd s) ∈ fourᶜ}
      have he : (⟨(corner s z).val.1+1,hn⟩ : Row) =
          ⟨even (!z),(gap s (!z)).property⟩ := Subtype.ext (odd_next z)
      let read (q : Row) : ℝ := join (vertical (v (corner s z)) true)
        (vertical (v ⟨(q.val,odd s),q.property⟩) false)
      change read ⟨(corner s z).val.1+1,hn⟩ = read ⟨even (!z),(gap s (!z)).property⟩
      exact congrArg read he
    _ = join (vertical (v (gap s (!z))) false) (vertical (v (corner s z)) true) := join_comm _ _
    _ = _ := by
      refine (join_comp (turnOdd s b c) (vertical (v (gap s (!z))) false)
        (vertical (v (corner s z)) true)).symm.trans ?_
      apply congrArg₂ (fun (x y : Line n m c) => join x y)
      · funext j
        change _ = (arrangeOuter d a b c n m v).2.1 s (!z) (endpoint d (!z)) j
        rw [arrange_gap, (even_orientation (!z) d a).endpoint, Bool.xor_self]
        rfl
      · funext j
        change _ = (arrangeOuter d a b c n m v).2.2 s z (endpoint a (!z)) j
        rw [arrange_corner, (odd_orientation z d a).endpoint, Bool.xor_not_self]
        rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
