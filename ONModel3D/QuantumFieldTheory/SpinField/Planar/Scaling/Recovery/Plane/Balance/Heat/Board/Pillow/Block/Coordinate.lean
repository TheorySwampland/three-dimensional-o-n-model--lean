module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Block.Step

/-! The two physical coordinate formulas for moving within a block
and for crossing to a retained neighbour. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal (Cell)
open Pressure.Thermal.Pillow (Tile shape target)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))

theorem forward_x_inner (p : ↥keep) (i : Fin (W p.val.1).val) (j : Fin (H p.val.2).val)
    (hi : i.val+1 < (W p.val.1).val) :
    forward W H keep 0 ⟨p,i,j⟩ = some ⟨p,⟨i.val+1,hi⟩,j⟩ := by
  unfold forward advanceRaw
  rw [dite_eq_left (show coordinate W H keep ⟨p,i,j⟩ 0+1 <
    (shape W H keep (p,false) 0).val from hi)]
  rfl

theorem forward_y_inner (p : ↥keep) (i : Fin (W p.val.1).val) (j : Fin (H p.val.2).val)
    (hj : j.val+1 < (H p.val.2).val) :
    forward W H keep 1 ⟨p,i,j⟩ = some ⟨p,i,⟨j.val+1,hj⟩⟩ := by
  unfold forward advanceRaw
  rw [dite_eq_left (show coordinate W H keep ⟨p,i,j⟩ 1+1 <
    (shape W H keep (p,false) 1).val from hj)]
  rfl

theorem forward_x_next (p : ↥keep) (i : Fin (W p.val.1).val) (j : Fin (H p.val.2).val)
    (hi : (W p.val.1).val ≤ i.val+1) (h : (p.val.1+1,p.val.2) ∈ keep) :
    forward W H keep 0 ⟨p,i,j⟩ = some ⟨⟨(p.val.1+1,p.val.2),h⟩,0,j⟩ := by
  unfold forward advanceRaw
  rw [dite_eq_right (show ¬coordinate W H keep ⟨p,i,j⟩ 0+1 <
    (shape W H keep (p,false) 0).val from not_lt.mpr hi)]
  rw [dite_eq_left (show target 0 true false p.val ∈ keep from h)]
  apply congrArg some
  apply (block W H keep).injective
  apply Subtype.ext
  refine Cell.ext rfl fun j => ?_
  fin_cases j
  · change (0:ℤ) = ((0 : Fin (W (p.val.1+1)).val).val : ℤ)
    rw [Fin.val_zero,Nat.cast_zero]
  · rfl

theorem forward_y_next (p : ↥keep) (i : Fin (W p.val.1).val) (j : Fin (H p.val.2).val)
    (hj : (H p.val.2).val ≤ j.val+1) (h : (p.val.1,p.val.2+1) ∈ keep) :
    forward W H keep 1 ⟨p,i,j⟩ = some ⟨⟨(p.val.1,p.val.2+1),h⟩,i,0⟩ := by
  unfold forward advanceRaw
  rw [dite_eq_right (show ¬coordinate W H keep ⟨p,i,j⟩ 1+1 <
    (shape W H keep (p,false) 1).val from not_lt.mpr hj)]
  rw [dite_eq_left (show target 1 true false p.val ∈ keep from h)]
  apply congrArg some
  apply (block W H keep).injective
  apply Subtype.ext
  refine Cell.ext rfl fun j => ?_
  fin_cases j
  · rfl
  · change (0:ℤ) = ((0 : Fin (H (p.val.2+1)).val).val : ℤ)
    rw [Fin.val_zero,Nat.cast_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
