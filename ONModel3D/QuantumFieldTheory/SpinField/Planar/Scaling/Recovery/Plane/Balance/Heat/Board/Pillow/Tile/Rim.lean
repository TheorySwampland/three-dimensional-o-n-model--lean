module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Arrange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Orientation

/-! The two labelled horizontal edges meet the same physical
coordinate on the holes and on the complementary gap tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal.Pillow (alternate four)
open Space
variable (d a b c : ℕ+) {n m : ℕ}
local notation "W" => alternate d a
local notation "H" => alternate b c

abbrev Marks (n m : ℕ) (d : ℕ+) := Bool → Bool → Bool → Label n m d

def innerMark (p : Fin m → (surface W H four).Signs n 1) : Marks n m d :=
  fun s r t i => tag W H four 1 p (Bool.xor s r) (insideBlock d a b c s r t i)

def outerMark (p : Fin m → (surface W H fourᶜ).Signs n 1) : Marks n m d :=
  fun s r t i => tag W H fourᶜ 1 p (!(Bool.xor s r)) (outsideBlock d a b c s r t i)

theorem turn_oriented (s : Bool) : Oriented s (turn s d a) := turn_val s d a

theorem turnOdd_oriented (s : Bool) : Oriented s (turnOdd s d a) := turnOdd_val s d a

private theorem rim_inner (p : Fin m → (surface W H four).Signs n 1) (s r t : Bool) :
    innerMark d a b c p s r t =
      fun i => rim W H four p (hole r t) (Bool.xor r (!s)) (turn t d a i) := by
  funext i
  have he : (if s then (0 : Fin b.val) else Fin.rev 0) = endpoint b (!s) := by cases s <;> rfl
  have hz : (!(Bool.xor r (!s))) = Bool.xor s r := by cases r <;> cases s <;> rfl
  unfold innerMark rim insideBlock
  rw [he,(turn_oriented b c r).endpoint,hz]
  rfl

private theorem rim_outer (p : Fin m → (surface W H fourᶜ).Signs n 1) (s r t : Bool) :
    outerMark d a b c p s r t =
      fun i => rim W H fourᶜ p (gap s t) (Bool.xor s r) (turn t d a i) := by
  funext i
  unfold outerMark rim outsideBlock
  rw [show (if r then Fin.rev (0 : Fin c.val) else 0) = endpoint c r from rfl,
    (turnOdd_oriented b c s).endpoint]
  rfl

theorem array_hole (v : Pieces W H four n m) (r t : Bool) :
    arrangeInner d a b c n m v r t =
      fun i j => v (hole r t) (turn t d a i) (turn r b c j) :=
  funext fun i => funext (arrange_hole d a b c v r t i)

theorem array_band (v : Pieces W H fourᶜ n m) (r z : Bool) :
    (arrangeOuter d a b c n m v).1 r z =
      fun i j => v (band r z) (turnOdd z d a i) (turn r b c j) :=
  funext fun i => funext (arrange_band d a b c v r z i)

theorem array_gap (v : Pieces W H fourᶜ n m) (s t : Bool) :
    (arrangeOuter d a b c n m v).2.1 s t =
      fun i j => v (gap s t) (turn t d a i) (turnOdd s b c j) :=
  funext fun i => funext (arrange_gap d a b c v s t i)

theorem array_corner (v : Pieces W H fourᶜ n m) (s z : Bool) :
    (arrangeOuter d a b c n m v).2.2 s z =
      fun i j => v (corner s z) (turnOdd z d a i) (turnOdd s b c j) :=
  funext fun i => funext (arrange_corner d a b c v s z i)

theorem hole_end (p : Fin m → (surface W H four).Signs n 1) (v : Pieces W H four n m)
    (s r t : Bool) :
    cover (innerMark d a b c p s r t) (horizontal (arrangeInner d a b c n m v r t) (!s)) =
      cover (rim W H four p (hole r t) (Bool.xor r (!s)))
        (horizontal (v (hole r t)) (Bool.xor r (!s))) := by
  rw [rim_inner]
  have he : horizontal (arrangeInner d a b c n m v r t) (!s) =
      fun i => horizontal (v (hole r t)) (Bool.xor r (!s)) (turn t d a i) := by
    rw [array_hole]
    exact (turn_oriented b c r).horizontal (turn t d a) (v (hole r t)) (!s)
  rw [he]
  exact cover_comp (turn t d a) _ _

theorem gap_end (p : Fin m → (surface W H fourᶜ).Signs n 1) (v : Pieces W H fourᶜ n m)
    (s r t : Bool) :
    cover (outerMark d a b c p s r t) (horizontal ((arrangeOuter d a b c n m v).2.1 s t) r) =
      cover (rim W H fourᶜ p (gap s t) (Bool.xor s r))
        (horizontal (v (gap s t)) (Bool.xor s r)) := by
  rw [rim_outer]
  have he : horizontal ((arrangeOuter d a b c n m v).2.1 s t) r =
      fun i => horizontal (v (gap s t)) (Bool.xor s r) (turn t d a i) := by
    rw [array_gap]
    exact (turnOdd_oriented b c s).horizontal (turn t d a) (v (gap s t)) r
  rw [he]
  exact cover_comp (turn t d a) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
