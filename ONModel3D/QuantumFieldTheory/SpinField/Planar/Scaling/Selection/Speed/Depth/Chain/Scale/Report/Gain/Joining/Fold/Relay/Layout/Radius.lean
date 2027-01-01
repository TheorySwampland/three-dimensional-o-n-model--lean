module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Placement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Round the first physical wall once. Later walls advance by the
exact integer ratio even though the corresponding reports are rounded
separately at every level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

def level (b r : Spacing) (i : ℕ) : Spacing :=
  ⟨b.val^i*r.val,mul_pos (pow_pos b.property i) r.property⟩

def height (R r : Spacing) := ⌊R.val*r.val⌋₊

def wall (L B : ℕ) (R r : Spacing) (i : ℕ) :=
  B^i * ⌊(width L:ℝ)*(R.val*r.val)⌋₊

variable {b R r : Spacing} {L B : ℕ}

theorem level_next (b r : Spacing) (i : ℕ) :
    (level b r (i+1)).val = b.val*(level b r i).val := by
  simp only [level,pow_succ',mul_assoc]

theorem level_zero (b r : Spacing) : level b r 0 = r := by
  apply Subtype.ext
  simp only [level,pow_zero,one_mul]

theorem wall_next (L B : ℕ) (R r : Spacing) (i : ℕ) :
    wall L B R r (i+1) = B * wall L B R r i := by
  rw [wall,wall,pow_succ',mul_assoc]

theorem height_le (R r : Spacing) : (height R r:ℝ) ≤ R.val*r.val :=
  Nat.floor_le (mul_nonneg R.property.le r.property.le)

theorem le_height (R r : Spacing) : R.val*r.val < (height R r:ℝ)+1 :=
  Nat.lt_floor_add_one _

theorem larger (h : 4 ≤ b.val) (R r : Spacing) (i : ℕ) :
    4*height R (level b r i) ≤ height R (level b r (i+1)) := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat,level_next,mul_left_comm R.val]
  exact mul_le_mul h (height_le ..) (Nat.cast_nonneg _) b.property.le

theorem wall_le (hb : b.val = B) (L : ℕ) (R r : Spacing) (i : ℕ) :
    (wall L B R r i : ℝ) ≤ width L * (R.val*(level b r i).val) := by
  rw [wall,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg R.property.le r.property.le)))
    (pow_nonneg (Nat.cast_nonneg _) i)).trans_eq ?_
  simp only [level,hb]
  ring

theorem aligned (hb : b.val = B) (hr : 4 ≤ R.val*r.val) (L i : ℕ) :
    3*(width L*height R (level b r i)) ≤ 4*wall L B R r i := by
  have hl : 4 ≤ (width L:ℝ)*(R.val*r.val) :=
    hr.trans (le_mul_of_one_le_left (mul_nonneg R.property.le r.property.le)
      (Nat.one_le_cast.mpr (width_pos L)))
  have hh : 3*((width L:ℝ)*(R.val*r.val)) ≤ 4*(⌊(width L:ℝ)*(R.val*r.val)⌋₊:ℝ) := by
    linarith only [hl,Nat.lt_floor_add_one ((width L:ℝ)*(R.val*r.val))]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [wall]
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (height_le ..) (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  simp only [level,hb]
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) i)]

theorem separated (hb : b.val = B) (hB : 32 ≤ b.val) (L : ℕ) (R r : Spacing) (i : ℕ) :
    32*(wall L B R r i:ℝ) ≤ width L * (height R (level b r (i+1))+1:ℝ) := by
  have h := mul_le_mul hB (wall_le hb L R r i) (Nat.cast_nonneg _) b.property.le
  refine h.trans ?_
  rw [mul_left_comm b.val,mul_left_comm b.val]
  exact mul_le_mul_of_nonneg_left (by rw [← level_next]; exact (le_height ..).le)
    (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
