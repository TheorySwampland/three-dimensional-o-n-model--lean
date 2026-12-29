module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

/-! Arrange the physical pieces into grids with common rectangular coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal.Pillow (alternate four)

abbrev Grid (n m : ℕ) (w h : ℕ+) := Bool → Bool → Space.Rect n m w h

abbrev Outer (n m : ℕ) (d a b c : ℕ+) := Grid n m a b × Grid n m d c × Grid n m a c

private def rectCongr {n m : ℕ} {w h w' h' : ℕ+}
    (e : Fin w.val ≃ Fin w'.val) (f : Fin h.val ≃ Fin h'.val) :
    Space.Rect n m w' h' ≃ Space.Rect n m w h :=
  e.symm.arrowCongr (f.symm.arrowCongr (Equiv.refl _))

variable (d a b c : ℕ+)

local notation "W" => alternate d a
local notation "H" => alternate b c

/-- Arrange the four holes by row and then by column. -/
def arrangeInner (n m : ℕ) : Pieces W H four n m ≃ Grid n m d b :=
  (Equiv.piCongrLeft' (fun p : ↥four => Space.Rect n m (W p.val.1) (H p.val.2)) inner.symm).trans
    ((Equiv.piCongrRight (fun p : Bool × Bool => rectCongr (turn p.2 d a) (turn p.1 b c))).trans
      (Equiv.curry Bool Bool _))

/-- Arrange the complement into grids of bands, gaps, and corners. -/
def arrangeOuter (n m : ℕ) : Pieces W H fourᶜ n m ≃ Outer n m d a b c := by
  let rect (p : ↥(fourᶜ)) := Space.Rect n m (W p.val.1) (H p.val.2)
  let fiber (q : (Bool × Bool) ⊕ (Bool × Bool) ⊕ (Bool × Bool)) := rect (outer q)
  let reindex := Equiv.piCongrLeft' rect outer.symm
  let split := (Equiv.sumPiEquivProdPi fiber).trans
    ((Equiv.refl _).prodCongr (Equiv.sumPiEquivProdPi (fun q => fiber (.inr q))))
  let bands := (Equiv.piCongrRight (fun p : Bool × Bool =>
    rectCongr (n := n) (m := m) (turnOdd p.2 d a) (turn p.1 b c))).trans (Equiv.curry Bool Bool _)
  let gaps := (Equiv.piCongrRight (fun p : Bool × Bool =>
    rectCongr (n := n) (m := m) (turn p.2 d a) (turnOdd p.1 b c))).trans (Equiv.curry Bool Bool _)
  let corners := (Equiv.piCongrRight (fun p : Bool × Bool =>
    rectCongr (n := n) (m := m) (turnOdd p.2 d a) (turnOdd p.1 b c))).trans (Equiv.curry Bool Bool _)
  exact reindex.trans (split.trans (bands.prodCongr (gaps.prodCongr corners)))

variable {n m : ℕ}

@[simp] theorem arrange_hole (v : Pieces W H four n m) (r t : Bool)
    (i : Fin d.val) (j : Fin b.val) :
    arrangeInner d a b c n m v r t i j = v (hole r t) (turn t d a i) (turn r b c j) := by rfl

@[simp] theorem arrange_band (v : Pieces W H fourᶜ n m) (r z : Bool)
    (i : Fin a.val) (j : Fin b.val) :
    (arrangeOuter d a b c n m v).1 r z i j = v (band r z) (turnOdd z d a i) (turn r b c j) := by rfl

@[simp] theorem arrange_gap (v : Pieces W H fourᶜ n m) (s t : Bool)
    (i : Fin d.val) (j : Fin c.val) :
    (arrangeOuter d a b c n m v).2.1 s t i j = v (gap s t) (turn t d a i) (turnOdd s b c j) := by rfl

@[simp] theorem arrange_corner (v : Pieces W H fourᶜ n m) (s z : Bool)
    (i : Fin a.val) (j : Fin c.val) :
    (arrangeOuter d a b c n m v).2.2 s z i j = v (corner s z) (turnOdd z d a i) (turnOdd s b c j) := by rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
