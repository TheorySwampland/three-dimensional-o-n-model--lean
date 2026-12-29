module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Port.Basic
import Mathlib.Data.Fin.Rev

/-! Physical y-leg labels for the four holes and their complement. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Port

open Pressure.Thermal.Pillow (Tile fourSize four alternate shape target)

/-- The hole in row `r` and column `t`. -/
def hole (r t : Bool) : Tile fourSize :=
  (if t then 2 else 0, if r then 2 else 0)

private abbrev Flags := Bool × Bool × Bool

private def tiles (outer : Bool) : Finset (Tile fourSize) :=
  if outer then fourᶜ else four

private def source (outer : Bool) (label : Flags) : Tile fourSize × Bool :=
  let side := Bool.xor label.1 label.2.1
  let p := hole label.2.1 label.2.2
  if outer then (target 1 true side p, !side) else (p, side)

private theorem source_mem : ∀ outer label, (source outer label).1 ∈ tiles outer := by decide

private theorem source_cut : ∀ outer label,
    target 1 true (source outer label).2 (source outer label).1 ∉ tiles outer := by decide

private theorem source_injective : ∀ outer, Function.Injective (source outer) := by decide

private theorem source_complete : ∀ outer p side,
    p ∈ tiles outer → target 1 true side p ∉ tiles outer →
      ∃ label, source outer label = (p, side) := by decide

private def boundaryTile (outer : Bool) (label : Flags) : Boundary (tiles outer) :=
  ⟨(⟨(source outer label).1, source_mem outer label⟩, (source outer label).2),
    source_cut outer label⟩

private def tileEquiv (outer : Bool) : Flags ≃ Boundary (tiles outer) :=
  Equiv.ofBijective (boundaryTile outer) ⟨by
    intro a b h
    apply source_injective outer
    exact congrArg (fun p : Boundary (tiles outer) => (p.val.1.val, p.val.2)) h, by
    intro p
    obtain ⟨l, hl⟩ := source_complete outer p.val.1.val p.val.2 p.val.1.property p.property
    have hside : (source outer l).2 = p.val.2 := congrArg Prod.snd hl
    exact ⟨l, Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hl)) hside)⟩⟩

private theorem source_width (d a b c : ℕ+) (outer : Bool) (l : Flags) :
    shape (alternate d a) (alternate b c) (tiles outer) (boundaryTile outer l).val 0 = d := by
  change alternate d a (source outer l).1.1 = d
  have h : (source outer l).1.1 = (hole l.2.1 l.2.2).1 := by cases outer <;> rfl
  rw [h]
  cases l.2.2 <;> simp [hole]

private theorem source_even : ∀ outer l,
    ((source outer l).1.2 = 0 ∨ (source outer l).1.2 = 2) ↔ outer = false := by decide

private theorem source_height (d a b c : ℕ+) (outer : Bool) (l : Flags) :
    shape (alternate d a) (alternate b c) (tiles outer) (boundaryTile outer l).val 1 =
      if outer then c else b := by
  change alternate b c (source outer l).1.2 = _
  simp only [alternate, source_even]
  cases outer <;> rfl

private def turn (side : Bool) (d : ℕ+) : Equiv.Perm (Fin d.val) :=
  if side then Fin.revPerm else Equiv.refl _

/-- Read the transverse label in the flipped column and then in the source sheet. -/
def transverse (t side : Bool) {d : ℕ+} (i : Fin d.val) : Fin d.val :=
  turn side d (turn t d i)

private def group (d : ℕ+) : (Bool × Bool × Bool × Fin d.val) ≃ (Flags × Fin d.val) :=
  (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc Bool Bool (Fin d.val)).symm).trans
    (Equiv.prodAssoc Bool (Bool × Bool) (Fin d.val)).symm

private def equiv (outer : Bool) (d a b c : ℕ+) :
    (Bool × Bool × Bool × Fin d.val) ≃
      (surface (alternate d a) (alternate b c) (tiles outer)).Cut 1 :=
  (group d).trans <| (Equiv.sigmaEquivProd Flags (Fin d.val)).symm.trans <|
    (Equiv.sigmaCongr (tileEquiv outer) (fun l =>
      ((turn l.2.2 d).trans (turn (source outer l).2 d)).trans
        (finCongr (congrArg (fun n : ℕ+ => n.val) (source_width d a b c outer l).symm)))).trans
      (boundary (alternate d a) (alternate b c) (tiles outer))

/-- Identify each physical y leg with its source cell in the doubled holes. -/
def inside (d a b c : ℕ+) :
    (Bool × Bool × Bool × Fin d.val) ≃ (surface (alternate d a) (alternate b c) four).Cut 1 :=
  equiv false d a b c

/-- Identify each physical y leg with its source cell in the doubled complement. -/
def outside (d a b c : ℕ+) :
    (Bool × Bool × Bool × Fin d.val) ≃ (surface (alternate d a) (alternate b c) fourᶜ).Cut 1 :=
  equiv true d a b c

theorem inside_tile (d a b c : ℕ+) (s r t : Bool) (i : Fin d.val) :
    let x := (inside d a b c (s,r,t,i)).val
    (x.tile.1.val, x.tile.2) = (hole r t, Bool.xor s r) := by rfl

theorem outside_tile (d a b c : ℕ+) (s r t : Bool) (i : Fin d.val) :
    let x := (outside d a b c (s,r,t,i)).val
    (x.tile.1.val, x.tile.2) = (target 1 true (Bool.xor s r) (hole r t), !(Bool.xor s r)) := by rfl

theorem inside_transverse (d a b c : ℕ+) (s r t : Bool) (i : Fin d.val) :
    (inside d a b c (s,r,t,i)).val.coord 0 = (transverse t (Bool.xor s r) i).val := by rfl

theorem outside_transverse (d a b c : ℕ+) (s r t : Bool) (i : Fin d.val) :
    (outside d a b c (s,r,t,i)).val.coord 0 = (transverse t (!(Bool.xor s r)) i).val := by rfl

theorem inside_last (d a b c : ℕ+) (s r t : Bool) (i : Fin d.val) :
    (inside d a b c (s,r,t,i)).val.coord 1 = (b.val : ℤ) - 1 := by
  change ((shape (alternate d a) (alternate b c) (tiles false)
    (boundaryTile false (s,r,t)).val 1).val : ℤ) - 1 = _
  rw [source_height]
  rfl

theorem outside_last (d a b c : ℕ+) (s r t : Bool) (i : Fin d.val) :
    (outside d a b c (s,r,t,i)).val.coord 1 = (c.val : ℤ) - 1 := by
  change ((shape (alternate d a) (alternate b c) (tiles true)
    (boundaryTile true (s,r,t)).val 1).val : ℤ) - 1 = _
  rw [source_height]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Port
end
