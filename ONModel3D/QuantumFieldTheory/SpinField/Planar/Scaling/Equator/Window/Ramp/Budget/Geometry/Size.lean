module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Count
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer block sizes and clearances on a single lattice pair.
All losses from rounding are paid before the choice of a sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

def side (N d : ℝ) := ⌈N ^ (1 - d/3)⌉₊

def padding (R : ℕ) (N β : ℝ) := ⌈(R:ℝ) * N ^ (-(3*β))⌉₊

structure Size (R r : ℕ) (N d β : ℝ) : Prop where
  positive : 0 < r
  ratio : (R:ℝ) / r = N
  one : 1 ≤ N
  lower : 1 ≤ d
  upper : d ≤ 3/2
  pos : 0 < β
  small : 12 * β ≤ 1
  large : 8 ≤ N ^ β

variable {R r : ℕ} {N d β x C : ℝ}

namespace Size

variable (a : Size R r N d β)
include a

theorem base : 0 < N := zero_lt_one.trans_le a.one

theorem exact_radius : (R:ℝ) = (r:ℝ) * N :=
  by rw [← a.ratio,mul_div_cancel₀ _ (Nat.cast_pos.mpr a.positive).ne']

theorem side_pos : 0 < side N d :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos a.base _)

theorem side_bound : N^(1-d/3) ≤ side N d ∧ (side N d : ℝ) ≤ 2 * N^(1-d/3) := by
  have h := Real.one_le_rpow a.one (by linarith [a.upper] : 0 ≤ 1-d/3)
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith)⟩

theorem unrounded : (R:ℝ) * N^(-(3*β)) = r * N^(1-3*β) := by
  rw [a.exact_radius,mul_assoc,sub_eq_add_neg,Real.rpow_add a.base,Real.rpow_one]

theorem padding_bound : (R:ℝ) * N^(-(3*β)) ≤ padding R N β ∧
    (padding R N β : ℝ) ≤ 2 * (R * N^(-(3*β))) := by
  have h : 1 ≤ (R:ℝ) * N^(-(3*β)) := by
    rw [a.unrounded]
    exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr a.positive)
      (Real.one_le_rpow a.one (by linarith [a.small]))
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith)⟩

theorem fits (hc : C ≤ N^β) (hx : x ≤ 1-4*β) :
    (r:ℝ) * (C * N^x) ≤ padding R N β := by
  refine le_trans ?_ a.padding_bound.1
  rw [a.unrounded]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg a.base.le _)).trans ?_
  rw [← Real.rpow_add a.base]
  exact Real.rpow_le_rpow_of_exponent_le a.one (by linarith)

theorem block_fits : r * side N d ≤ padding R N β := by
  have h := a.fits (by linarith [a.large] : 2 ≤ N^β)
    (by linarith [a.small,a.lower] : 1-d/3 ≤ 1-4*β)
  exact_mod_cast (mul_le_mul_of_nonneg_left a.side_bound.2 (Nat.cast_nonneg r)).trans h

theorem width {u : ℝ} (hu : 0 < u) (hw : 1 / u ≤ N^β) :
    32 * (padding R N β : ℝ) ≤ u * R := by
  have ha : 64 ≤ N^β * N^β := by nlinarith [a.large]
  have hb : N^(-β) ≤ u := by
    rw [Real.rpow_neg a.base.le,inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos a.base _)]
    exact (div_le_iff₀' hu).mp hw
  calc
    _ ≤ 64 * N^(-(3*β)) * R := by linarith only [a.padding_bound.2]
    _ ≤ N^(-β) * R := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg a.base.le _)).trans_eq ?_
      rw [← Real.rpow_add a.base,← Real.rpow_add a.base]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)

theorem block_le : r * side N d ≤ R := by
  have h := a.width (show (0:ℝ) < 1 by exact zero_lt_one) (by linarith [a.large])
  exact a.block_fits.trans (Nat.cast_le.mp
    (show (padding R N β : ℝ) ≤ R by linarith [Nat.cast_nonneg (α := ℝ) (padding R N β)]))

theorem clearance : 0 < N^(-(4*β)) ∧ N^(-(4*β)) ≤ 1 ∧
    1 / N^(-(4*β)) ≤ N^(4*β) ∧ 3 * (N^(-(4*β)) * R) ≤ padding R N β := by
  refine ⟨Real.rpow_pos_of_pos a.base _,Real.rpow_le_one_of_one_le_of_nonpos a.one
    (by linarith [a.pos]), ?_, ?_⟩
  · rw [Real.rpow_neg a.base.le,one_div,inv_inv]
  refine le_trans ?_ a.padding_bound.1
  rw [← mul_assoc,mul_comm (R:ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (by linarith [a.large] : 3 ≤ N^β)
    (Real.rpow_nonneg a.base.le _)).trans_eq ?_
  rw [← Real.rpow_add a.base]
  congr 1
  ring

end Size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
