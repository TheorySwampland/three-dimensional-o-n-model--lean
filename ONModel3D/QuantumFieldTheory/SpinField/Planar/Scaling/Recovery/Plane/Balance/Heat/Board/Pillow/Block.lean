module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Double
import Mathlib.Tactic.FinCases

/-! The retained physical sheet in block coordinates. The first finite
coordinate runs along the width and the second along the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal (Cell)
open Pressure.Thermal.Pillow (Tile shape)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))

abbrev Block := Σ p : ↥keep, Fin (W p.val.1).val × Fin (H p.val.2).val

def sheet (s : Bool) (x : Block W H keep) : Cell (shape W H keep) where
  tile := (x.1,s)
  coord := ![(x.2.1.val:ℤ),(x.2.2.val:ℤ)]
  valid := by
    intro j
    fin_cases j
    · exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr x.2.1.isLt⟩
    · exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr x.2.2.isLt⟩

@[simp] theorem sheet_tile (s : Bool) (x : Block W H keep) :
    (sheet W H keep s x).tile = (x.1,s) := rfl

@[simp] theorem sheet_coord_zero (s : Bool) (x : Block W H keep) :
    (sheet W H keep s x).coord 0 = x.2.1.val := rfl

@[simp] theorem sheet_coord_one (s : Bool) (x : Block W H keep) :
    (sheet W H keep s x).coord 1 = x.2.2.val := rfl

def block : Block W H keep ≃ (surface W H keep).Site where
  toFun x := ⟨sheet W H keep false x,rfl⟩
  invFun x := ⟨x.val.tile.1,
    ⟨(x.val.coord 0).toNat,(Int.toNat_lt (x.val.valid 0).1).mpr (x.val.valid 0).2⟩,
    ⟨(x.val.coord 1).toNat,(Int.toNat_lt (x.val.valid 1).1).mpr (x.val.valid 1).2⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by
    apply Subtype.ext
    refine Cell.ext (Prod.ext rfl x.property.symm) fun j => ?_
    fin_cases j
    · exact Int.toNat_of_nonneg (x.val.valid 0).1
    · exact Int.toNat_of_nonneg (x.val.valid 1).1

theorem block_val (x : Block W H keep) :
    (block W H keep x).val = sheet W H keep false x := rfl

@[simp] theorem block_tile (x : Block W H keep) :
    (block W H keep x).val.tile = (x.1,false) := rfl

theorem block_coord (x : Block W H keep) :
    (block W H keep x).val.coord = ![(x.2.1.val:ℤ),(x.2.2.val:ℤ)] := rfl

@[simp] theorem block_coord_zero (x : Block W H keep) :
    (block W H keep x).val.coord 0 = x.2.1.val := rfl

@[simp] theorem block_coord_one (x : Block W H keep) :
    (block W H keep x).val.coord 1 = x.2.2.val := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
