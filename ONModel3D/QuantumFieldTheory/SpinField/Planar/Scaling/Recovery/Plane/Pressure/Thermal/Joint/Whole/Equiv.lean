module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Basic
import Mathlib.Tactic.FinCases

/-! Explicit lattice coordinates turn the whole tiled section into a flat torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Scaling.Equator.Loop.Time.Light.Slab

variable {N : ℕ+}

def axes (W H : ZMod N.val → ℕ+) :
    (Σ i : Pillow.Tile N, Sheet (fullShape W H) i) ≃
      (Σ i : ZMod N.val, ZMod (W i).val) × (Σ i : ZMod N.val, ZMod (H i).val) where
  toFun x := (⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩)
  invFun x := ⟨(x.1.1,x.2.1),(x.1.2,x.2.2)⟩
  left_inv := by rintro ⟨⟨i,j⟩,⟨x,y⟩⟩; rfl
  right_inv := by rintro ⟨⟨i,x⟩,⟨j,y⟩⟩; rfl

def wholeEquiv (W H : ZMod N.val → ℕ+) :
    Cell (fullShape W H) ≃ Flat.Section (length W) (length H) :=
  (sheetEquiv (fullShape W H)).symm.trans
    ((axes W H).trans ((axisEquiv W).prodCongr (axisEquiv H)))

theorem wholeEquiv_apply (W H : ZMod N.val → ℕ+) (x : Cell (fullShape W H)) :
    wholeEquiv W H x =
      ((offset W x.tile.1.val : ZMod (length W).val) + (x.coord 0 : ZMod (length W).val),
        (offset H x.tile.2.val : ZMod (length H).val) + (x.coord 1 : ZMod (length H).val)) := by
  exact Prod.ext (axis_coord W x.tile.1 (x.coord 0) (x.valid 0))
    (axis_coord H x.tile.2 (x.coord 1) (x.valid 1))

theorem whole_step (W H : ZMod N.val → ℕ+) (j : Fin 2) (x : Cell (fullShape W H)) :
    wholeEquiv W H ((whole W H).step j x) =
      wholeEquiv W H x + ![(1,0),(0,1)] j := by
  let g := whole W H
  by_cases h : x.coord j + 1 < (fullShape W H x.tile j).val
  · obtain ⟨ht,hc⟩ := g.step_inner h
    rw [wholeEquiv_apply,wholeEquiv_apply,ht,hc]
    fin_cases j <;> simp [Int.cast_add,add_assoc]
  have hx := (x.valid j).2
  have hwall : x.coord j+1 = ((fullShape W H x.tile j).val : ℤ) := by omega
  have htile : (g.cross j x).tile = tileStep j x.tile := rfl
  have hcoord (k : Fin 2) : (g.cross j x).coord k = if k = j then 0 else x.coord k := by
    simp [g, Gluing.cross, whole, flip]
  rw [g.step_outer (le_of_not_gt h),wholeEquiv_apply,wholeEquiv_apply,htile,hcoord 0,hcoord 1]
  fin_cases j
  · change x.coord 0 + 1 = ((W x.tile.1).val : ℤ) at hwall
    have hz : (x.coord 0 : ZMod (length W).val) + 1 =
        ((W x.tile.1).val : ZMod (length W).val) := by
      rw [← Int.cast_one, ← Int.cast_add, hwall, Int.cast_natCast]
    simp [tileStep,offset_next,add_assoc,hz]
  · change x.coord 1 + 1 = ((H x.tile.2).val : ℤ) at hwall
    have hz : (x.coord 1 : ZMod (length H).val) + 1 =
        ((H x.tile.2).val : ZMod (length H).val) := by
      rw [← Int.cast_one, ← Int.cast_add, hwall, Int.cast_natCast]
    simp [tileStep,offset_next,add_assoc,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
