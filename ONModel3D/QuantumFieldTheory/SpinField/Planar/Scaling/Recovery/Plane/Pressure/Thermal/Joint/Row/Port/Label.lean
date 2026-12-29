module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Port.Basic

/-! The port label records the front coordinate and the sheet of a horizontal cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Heat.Board.Pillow (surface mirror_coord)
open Balance.Heat.Board.Pillow.Port (cut_iff)
open Balance.Heat.Board.Pillow.Tile (even inner alternate_even)
open Balance.Joint.Column.Layer (bind)
open Pressure.Thermal.Pillow (alternate four shape)

variable (d a b c : ℕ+)

local notation "W" => alternate d a
local notation "H" => alternate b c
local notation "Y" => length H
local notation "D" => surface W H four

def endIndex (side : Bool) : Fin 2 := if side then 0 else 1

def portLabel (i : (D).Cut 0) : Rim Y :=
  ((inner.symm i.val.tile.1).2, endIndex i.val.tile.2,
    (wholeEquiv W H (front W H ((D).bind 0 i))).2)

private theorem tile_horizontal (p : ↥four) : p.val.1 = even (inner.symm p).2 := by
  obtain ⟨⟨r,t⟩,rfl⟩ := inner.surjective p
  rw [Equiv.symm_apply_apply]
  rfl

private theorem cut_horizontal (i : (D).Cut 0) :
    i.val.coord 0 + 1 = (d.val : ℤ) := by
  have h := ((cut_iff W H four 0 i.val).mp i.property).1
  change i.val.coord 0 + 1 = ((W i.val.tile.1.val.1).val : ℤ) at h
  rwa [tile_horizontal, alternate_even] at h

private theorem front_horizontal (i : (D).Cut 0) :
    (front W H ((D).bind 0 i)).tile.1 = i.val.tile.1.val.1 := by
  change ((D).origin i.val).val.tile.1.val.1 = _
  cases hi : i.val.tile.2
  · rw [(D).origin_left hi]
  · rw [(D).origin_right hi]
    rfl

private theorem front_coord (i : (D).Cut 0) :
    (front W H ((D).bind 0 i)).coord 0 = if i.val.tile.2 then 0 else (d.val : ℤ) - 1 := by
  change ((D).origin i.val).val.coord 0 = _
  have hc := cut_horizontal d a b c i
  cases hi : i.val.tile.2
  · rw [(D).origin_left hi]
    simpa using (show i.val.coord 0 = (d.val : ℤ) - 1 by omega)
  · rw [(D).origin_right hi]
    change (Balance.Heat.Board.Pillow.mirror W H four i.val).coord 0 = _
    rw [mirror_coord]
    change ((W i.val.tile.1.val.1).val : ℤ) - 1 - i.val.coord 0 = _
    rw [tile_horizontal, alternate_even]
    simpa using (show (d.val : ℤ) - 1 - i.val.coord 0 = 0 by omega)

private theorem val_last (m : ℕ+) : ((-1 : ZMod m.val).val : ℤ) = (m.val : ℤ) - 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt m.pos)
  rw [hn, ZMod.val_neg_one]
  omega

private theorem cast_end (m l : ℕ+) (side : Bool) :
    Int.cast (R := ZMod l.val) (if side then 0 else (m.val : ℤ) - 1) =
      Nat.cast (R := ZMod l.val) (if endIndex side = 0 then 0 else (-1 : ZMod m.val)).val := by
  cases side
  · change Int.cast (R := ZMod l.val) ((m.val : ℤ) - 1) = ((-1 : ZMod m.val).val : ZMod l.val)
    rw [← val_last m, Int.cast_natCast]
  · change Int.cast (R := ZMod l.val) 0 = ((0 : ZMod m.val).val : ZMod l.val)
    simp

theorem portLabel_left (i : (D).Cut 0) :
    wholeEquiv W H (front W H ((D).bind 0 i)) = left d a Y (pin d Y (portLabel d a b c i)) := by
  apply Prod.ext
  · rw [wholeEquiv_apply, front_horizontal, tile_horizontal, front_coord]
    exact congrArg (fun x : ZMod (length W).val => (offset W (even (inner.symm i.val.tile.1).2).val :
      ZMod (length W).val) + x) (cast_end d (length W) i.val.tile.2)
  · rfl

theorem portLabel_injective : Function.Injective (portLabel d a b c) := by
  intro i j hij
  have he := congrArg (fun p : Rim Y => p.2.1) hij
  change endIndex i.val.tile.2 = endIndex j.val.tile.2 at he
  have hside : i.val.tile.2 = j.val.tile.2 := by
    cases hi : i.val.tile.2 <;> cases hj : j.val.tile.2 <;> simp_all [endIndex]
  have hw := (portLabel_left d a b c i).trans
    ((congrArg (fun p => left d a Y (pin d Y p)) hij).trans (portLabel_left d a b c j).symm)
  have hb := front_injective W H ((wholeEquiv W H).injective hw)
  have ho := congrArg Subtype.val hb
  change ((D).origin i.val).val = ((D).origin j.val).val at ho
  apply Subtype.ext
  cases hi : i.val.tile.2
  · rwa [(D).origin_left hi, (D).origin_left (hside.symm.trans hi)] at ho
  · rw [(D).origin_right hi, (D).origin_right (hside.symm.trans hi)] at ho
    exact (D).involutive.injective ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
