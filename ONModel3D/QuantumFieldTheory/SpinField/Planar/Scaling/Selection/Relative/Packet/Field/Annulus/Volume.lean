module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Advance
import Mathlib.Tactic.Positivity

/-! The volume of a whole cell is paid for by the strict gap
above energy three. A new annular correction pays for precisely
one more cell before the next translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory
open Recovery.Layer.Band.Tree (extent width_combine width_extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

def volume (m t : ℕ) : ℝ := (width (extent m t):ℝ)^3

theorem volume_pos (m t : ℕ) : 0 < volume m t :=
  pow_pos (Nat.cast_pos.mpr (width_pos _)) _

theorem volume_eq (m t : ℕ) : volume m t = ((width m:ℝ)^(t+1))^3 := by
  rw [volume,width_extent,Nat.cast_pow]

theorem volume_succ (m t : ℕ) : volume m (t+1) = volume m t * (width m:ℝ)^3 := by
  rw [volume,extent,width_combine,Nat.cast_mul,mul_pow]
  rfl

theorem volume_add (m t k : ℕ) :
    volume m (t+k) = ((width m:ℝ)^3)^k * volume m t := by
  induction k with
  | zero => rw [Nat.add_zero,pow_zero,one_mul]
  | succ k ih => rw [Nat.add_succ,volume_succ,ih,pow_succ _ k,mul_right_comm]

def ratio (m : ℕ) (α : ℝ) := (width m:ℝ)^3 * (fraction m).val^α

theorem ratio_pos (m : ℕ) (α : ℝ) : 0 < ratio m α :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (width_pos _)) _)
    (Real.rpow_pos_of_pos (fraction m).property _)

theorem ratio_lt {m : ℕ} {α : ℝ} (hm : 2 < (width m:ℝ)) (ha : 3 < α) :
    ratio m α < 1 := by
  have h : 1 < (width m:ℝ) := one_lt_two.trans hm
  change (width m:ℝ)^3 * (width m:ℝ)⁻¹ ^ α < 1
  rw [Real.inv_rpow (Nat.cast_nonneg _),← div_eq_mul_inv,
    div_lt_one (Real.rpow_pos_of_pos (zero_lt_one.trans h) _)]
  simpa only [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    using Real.rpow_lt_rpow_of_exponent_lt h ha

variable {m : ℕ} {α D C x : ℝ}

theorem paid (t k : ℕ) (hx : x ≤ D * (((fraction m).val^α)^k * C)) :
    volume m (t+k) * x ≤ ratio m α ^ k * (D * (volume m t * C)) := by
  refine (mul_le_mul_of_nonneg_left hx (volume_pos m _).le).trans_eq ?_
  rw [volume_add,ratio,mul_pow]
  ring

theorem correction_paid (t k : ℕ) (hC : 0 ≤ C)
    (hx : x ≤ D * (((fraction m).val^α)^k * C)) :
    4*(width (extent m (t+k+1)):ℝ)^3 * x ≤
      ratio m α ^ k * ((6 + 4*(width m:ℝ)^3*D) * (volume m t * C)) := by
  change 4 * volume m (t+k+1) * x ≤ _
  have he : 4 * volume m (t+k+1) * x = 4 * (width m:ℝ)^3 * (volume m (t+k)*x) := by
    rw [volume_succ]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (paid t k hx) (by positivity : 0 ≤ 4*(width m:ℝ)^3)).trans ?_
  have hn := mul_nonneg (pow_nonneg (ratio_pos m α).le k)
    (mul_nonneg (volume_pos m t).le hC)
  linarith only [hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
