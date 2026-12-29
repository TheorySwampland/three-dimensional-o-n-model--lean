module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring.Path

/-! Group the complementary pillow rectangles in the order of the transverse transfer. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

namespace Space

/-- Read a rectangle with its two spatial coordinates exchanged. -/
def transposeRect (n m : ℕ) (w h : ℕ+) : Rect n m w h ≃ Rect n m h w :=
  Equiv.piComm (fun (_ : Fin w.val) (_ : Fin h.val) => Double.Column n m)

variable {n m : ℕ} {w h : ℕ+} (u : Rect n m w h)

@[simp] theorem transposeRect_apply (i : Fin h.val) (j : Fin w.val) :
    transposeRect n m w h u i j = u j i := rfl

@[simp] theorem horizontal_transposeRect (s : Bool) :
    horizontal (transposeRect n m w h u) s = vertical u s := rfl

@[simp] theorem vertical_transposeRect (s : Bool) :
    vertical (transposeRect n m w h u) s = horizontal u s := rfl

@[simp] theorem body_transposeRect [NeZero m] : body (transposeRect n m w h u) = body u := by
  have hsite : (∏ j, ∏ i, Double.siteWeight (u i j)) =
      ∏ i, ∏ j, Double.siteWeight (u i j) := Finset.prod_comm
  simp only [body, transposeRect_apply, hsite]
  ac_rfl

end Space

namespace Pillow.Tile

open Space

variable (n : ℕ) (T d a b c : ℕ+)

/-- The gaps are indexed by the active columns, and the other pieces form two belts. -/
def columnArrange : Outer n T.val d a b c ≃
    (Bool → Bool → Rect n T.val d c) × (Bool → Belt n T b c a) where
  toFun U :=
    (fun t s => U.2.1 s t,
      fun z => (fun r => transposeRect n T.val a b (U.1 r z),
        fun s => transposeRect n T.val a c (U.2.2 s z)))
  invFun U :=
    (fun r z => (transposeRect n T.val a b).symm ((U.2 z).1 r),
      (fun s t => U.1 t s, fun s z => (transposeRect n T.val a c).symm ((U.2 z).2 s)))
  left_inv := by rintro ⟨A,X,C⟩; rfl
  right_inv := by rintro ⟨X,Y⟩; rfl

variable (U : Outer n T.val d a b c)

@[simp] theorem columnArrange_gap (t s : Bool) :
    (columnArrange n T d a b c U).1 t s = U.2.1 s t := rfl

@[simp] theorem columnArrange_band (z r : Bool) :
    ((columnArrange n T d a b c U).2 z).1 r = transposeRect n T.val a b (U.1 r z) := rfl

@[simp] theorem columnArrange_corner (z s : Bool) :
    ((columnArrange n T d a b c U).2 z).2 s = transposeRect n T.val a c (U.2.2 s z) := rfl

end Pillow.Tile
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
end
