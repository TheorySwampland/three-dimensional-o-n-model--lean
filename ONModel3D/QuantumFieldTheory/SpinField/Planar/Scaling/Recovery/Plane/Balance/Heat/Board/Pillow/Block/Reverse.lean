module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Block.Step
import Mathlib.Tactic.FinCases

/-! A physical backward step is the same raw step on the mirrored
sheet, with both finite within-tile coordinates reversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal (Cell)
open Pressure.Thermal.Pillow (Tile shape target)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))

def flipBlock (x : Block W H keep) : Block W H keep :=
  ⟨x.1,x.2.1.rev,x.2.2.rev⟩

@[simp] theorem flipBlock_tile (x : Block W H keep) : (flipBlock W H keep x).1 = x.1 := rfl

@[simp] theorem flipBlock_twice (x : Block W H keep) :
    flipBlock W H keep (flipBlock W H keep x) = x := by
  obtain ⟨p,u,v⟩ := x
  simp only [flipBlock,Fin.rev_rev]

private theorem int_rev {n : ℕ} (u : Fin n) : (u.rev.val:ℤ) = (n:ℤ)-1-u.val := by
  rw [Fin.val_rev,Int.natCast_sub (Nat.succ_le_of_lt u.isLt)]
  omega

theorem rev_sheet (s : Bool) (x : Block W H keep) :
    (surface W H keep).rev (sheet W H keep s x) =
      sheet W H keep (!s) (flipBlock W H keep x) := by
  change mirror W H keep (sheet W H keep s x) = _
  apply Cell.ext
  · rw [mirror_tile,sheet_tile,sheet_tile,flipBlock_tile]
  · intro j
    rw [mirror_coord]
    fin_cases j
    · exact (int_rev x.2.1).symm
    · exact (int_rev x.2.2).symm

def backward (j : Fin 2) (x : Block W H keep) : Option (Block W H keep) :=
  (advanceRaw W H keep true j (flipBlock W H keep x)).map (flipBlock W H keep)

theorem backward_none_iff (j : Fin 2) (x : Block W H keep) :
    backward W H keep j x = none ↔ coordinate W H keep x j = 0 ∧
      target j false false x.1.val ∉ keep := by
  rw [backward,Option.map_eq_none_iff,advanceRaw_none_iff,flipBlock_tile]
  have ht : target j true true x.1.val = target j false false x.1.val := rfl
  rw [ht]
  suffices he : (shape W H keep (x.1,true) j).val ≤
      coordinate W H keep (flipBlock W H keep x) j+1 ↔ coordinate W H keep x j = 0 by
    rw [he]
  fin_cases j
  · change (W x.1.val.1).val ≤ x.2.1.rev.val+1 ↔ x.2.1.val = 0
    rw [Fin.val_rev]
    have h := x.2.1.isLt
    omega
  · change (H x.1.val.2).val ≤ x.2.2.rev.val+1 ↔ x.2.2.val = 0
    rw [Fin.val_rev]
    have h := x.2.2.isLt
    omega

theorem step_backward (j : Fin 2) (x : Block W H keep) :
    (surface W H keep).step j ((surface W H keep).rev (block W H keep x).val) =
      match backward W H keep j x with
      | some y => (surface W H keep).rev (block W H keep y).val
      | none => (block W H keep x).val := by
  have hx : (surface W H keep).rev (block W H keep x).val =
      sheet W H keep true (flipBlock W H keep x) := rev_sheet W H keep false x
  rw [hx,step_sheet]
  unfold backward
  cases advanceRaw W H keep true j (flipBlock W H keep x) with
  | none =>
    change (surface W H keep).rev (sheet W H keep true (flipBlock W H keep x)) = (block W H keep x).val
    rw [rev_sheet,flipBlock_twice,block_val]
    rfl
  | some y =>
    change sheet W H keep true y = (surface W H keep).rev (block W H keep (flipBlock W H keep y)).val
    rw [block_val,rev_sheet,flipBlock_twice]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
