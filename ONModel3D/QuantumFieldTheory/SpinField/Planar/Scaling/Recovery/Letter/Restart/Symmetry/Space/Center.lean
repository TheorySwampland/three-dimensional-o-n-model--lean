module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exact covariance of centers

Each reversed index acts by reflection about one half in the
corresponding normalized coordinates of the subdivision. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open Piece (Position Row)

variable {q r : ℕ}

private theorem reflect (i : Fin q) (x : ℝ) :
    (1-x+(i.rev.val : ℝ)) / q = 1 - (x+(i.val : ℝ)) / q := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  have h : i.rev.val+i.val+1 = q := by rw [Fin.val_rev]; omega
  have he : (i.rev.val : ℝ)+i.val+1 = q := by exact_mod_cast h
  field_simp
  linarith only [he]

theorem center_row (g : Space) (j : Row q r) :
    Bump.center (row q r g j) = point g (Bump.center j) := by
  funext k
  change (Bump.back ((g⁻¹).pull Fin.rev j.1)
      (Bump.back ((g⁻¹).pull Fin.rev j.2) Bump.half) - Bump.half) k =
    (g⁻¹).pull Neg.neg (Bump.center j) k
  simp only [Bump.center,Bump.back,Bump.half,Pi.sub_apply,Signed.pull,Signed.twist]
  split
  · rw [show (1:ℝ)/2 = 1 - 1/2 by norm_num,reflect,reflect]
    linarith
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
