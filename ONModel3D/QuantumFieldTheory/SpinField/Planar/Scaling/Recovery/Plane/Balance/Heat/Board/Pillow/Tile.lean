module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow
public import Mathlib.Data.Fin.Rev

/-! The four types of tiles in the alternating pillow arrangement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal.Pillow (FourIndex alternate four)

def even (i : Bool) : FourIndex := if i then 2 else 0

def odd (i : Bool) : FourIndex := if i then 3 else 1

def hole (r t : Bool) : ↥four := ⟨(even t,even r), by cases r <;> cases t <;> decide⟩

def band (r z : Bool) : ↥(fourᶜ) := ⟨(odd z,even r), by cases r <;> cases z <;> decide⟩

def gap (s t : Bool) : ↥(fourᶜ) := ⟨(even t,odd s), by cases s <;> cases t <;> decide⟩

def corner (s z : Bool) : ↥(fourᶜ) := ⟨(odd z,odd s), by cases s <;> cases z <;> decide⟩

@[simp] theorem hole_val (r t : Bool) : (hole r t).val = (even t,even r) := rfl

@[simp] theorem band_val (r z : Bool) : (band r z).val = (odd z,even r) := rfl

@[simp] theorem gap_val (s t : Bool) : (gap s t).val = (even t,odd s) := rfl

@[simp] theorem corner_val (s z : Bool) : (corner s z).val = (odd z,odd s) := rfl

def inner : (Bool × Bool) ≃ ↥four :=
  Equiv.ofBijective (fun p => hole p.1 p.2) (by decide)

/-- The complement consists of the bands, gaps and corners in that order. -/
def outer : ((Bool × Bool) ⊕ (Bool × Bool) ⊕ (Bool × Bool)) ≃ ↥(fourᶜ) :=
  Equiv.ofBijective (Sum.elim (fun p => band p.1 p.2)
    (Sum.elim (fun p => gap p.1 p.2) (fun p => corner p.1 p.2))) (by decide)

@[simp] theorem inner_apply (r t : Bool) : inner (r,t) = hole r t := rfl

@[simp] theorem outer_band (r z : Bool) : outer (.inl (r,z)) = band r z := rfl

@[simp] theorem outer_gap (s t : Bool) : outer (.inr (.inl (s,t))) = gap s t := rfl

@[simp] theorem outer_corner (s z : Bool) : outer (.inr (.inr (s,z))) = corner s z := rfl

@[simp] theorem alternate_even (d a : ℕ+) (i : Bool) : alternate d a (even i) = d := by
  cases i <;> simp [even]

@[simp] theorem alternate_odd (d a : ℕ+) (i : Bool) : alternate d a (odd i) = a := by
  cases i <;> simp [odd]

/-- Identify the coordinate on an even tile with the reflected coordinate in its copy. -/
def turn (i : Bool) (d a : ℕ+) : Fin d.val ≃ Fin (alternate d a (even i)).val :=
  (if i then Fin.revPerm else Equiv.refl (Fin d.val)).trans
    (finCongr (congrArg (fun n : ℕ+ => n.val) (alternate_even d a i).symm))

/-- The same coordinate identification on tiles of odd index. -/
def turnOdd (i : Bool) (d a : ℕ+) : Fin a.val ≃ Fin (alternate d a (odd i)).val :=
  (if i then Fin.revPerm else Equiv.refl (Fin a.val)).trans
    (finCongr (congrArg (fun n : ℕ+ => n.val) (alternate_odd d a i).symm))

@[simp] theorem turn_val (i : Bool) (d a : ℕ+) (k : Fin d.val) :
    (turn i d a k).val = (if i then k.rev else k).val := by
  cases i <;> rfl

@[simp] theorem turnOdd_val (i : Bool) (d a : ℕ+) (k : Fin a.val) :
    (turnOdd i d a k).val = (if i then k.rev else k).val := by
  cases i <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
