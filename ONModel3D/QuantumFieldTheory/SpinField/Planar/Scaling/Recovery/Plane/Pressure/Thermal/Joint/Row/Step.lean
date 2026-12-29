module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Definition

/-! Each last horizontal coordinate meets the first site of the next column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

variable (d a y : ℕ+)

private theorem last_succ (m : ℕ+) : (-1 : ZMod m.val).val.succ = m.val := by
  rcases m with ⟨_|m,hm⟩
  · exact (Nat.lt_irrefl _ hm).elim
  exact congrArg Nat.succ (ZMod.val_neg_one m)

theorem next_left (t : Bool) (z : ZMod y.val) :
    left d a y (t,-1,z) + (1,0) = right d a y (t,0,z) := by
  have he : odd t = even t + 1 := by cases t <;> decide
  have hd : alternate d a (even t) = d := by cases t <;> simp [even]
  simp only [left,right,Prod.mk_add_mk,he,offset_next,hd,ZMod.val_zero,
    Nat.cast_zero,add_zero,add_assoc,← Nat.cast_succ,last_succ]

theorem next_right (t : Bool) (z : ZMod y.val) :
    right d a y (t,-1,z) + (1,0) = left d a y (!t,0,z) := by
  have he : even (!t) = odd t + 1 := by cases t <;> decide
  have ha : alternate d a (odd t) = a := by cases t <;> simp [odd]
  simp only [left,right,Prod.mk_add_mk,he,offset_next,ha,ZMod.val_zero,
    Nat.cast_zero,add_zero,add_assoc,← Nat.cast_succ,last_succ]

private theorem step_val {m : ℕ+} {x : ZMod m.val} (hx : x ≠ -1) :
    (x+1).val = x.val.succ := by
  have hu : x.val < m.val := x.val_lt
  have he : x.val ≠ (-1 : ZMod m.val).val := by
    intro e
    exact hx (ZMod.val_injective m.val e)
  have ht := last_succ m
  have hb : x.val.succ < m.val := by omega
  have hs := ZMod.val_natCast_of_lt hb
  rwa [Nat.cast_succ,ZMod.natCast_zmod_val] at hs

theorem inside_left (t : Bool) {x : ZMod d.val} (hx : x ≠ -1) (z : ZMod y.val) :
    left d a y (t,x,z) + (1,0) = left d a y (t,x+1,z) := by
  simp only [left,Prod.mk_add_mk,add_zero,step_val hx,Nat.cast_succ,add_assoc]

theorem inside_right (t : Bool) {x : ZMod a.val} (hx : x ≠ -1) (z : ZMod y.val) :
    right d a y (t,x,z) + (1,0) = right d a y (t,x+1,z) := by
  simp only [right,Prod.mk_add_mk,add_zero,step_val hx,Nat.cast_succ,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
