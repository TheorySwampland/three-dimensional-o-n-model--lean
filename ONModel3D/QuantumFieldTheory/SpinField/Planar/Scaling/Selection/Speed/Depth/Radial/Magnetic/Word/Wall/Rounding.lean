module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Round the first radius of a chain once, then advance by exact
integer ratios. All the resulting physical times stay within a single
additional unit of the prescribed logarithmic interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical Real Network

variable {R : Spacing} {T L ρ : ℝ} {B k : ℕ}

/-- Radius of the innermost prediction wall in lattice units. -/
def radius (R : Spacing) (T ρ : ℝ) : ℕ := ⌊R.val * (ρ * exp T)⌋₊

theorem radius_lower (R : Spacing) (hρ : exp (-L) ≤ ρ) :
    R.val * exp (T-L) ≤ R.val * (ρ * exp T) := by
  rw [sub_eq_add_neg,exp_add,mul_comm (exp T)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ (exp_pos _).le) R.property.le

theorem radius_ge {M : ℕ} (h : (M:ℝ) ≤ R.val * exp (T-L)) (hρ : exp (-L) ≤ ρ) :
    M ≤ radius R T ρ := Nat.le_floor (h.trans (radius_lower R hρ))

private theorem lower (h : 1 ≤ radius R T ρ) (hρ : exp (-L) ≤ ρ) :
    exp (T-L-1) ≤ (radius R T ρ : ℝ) / R.val := by
  have h₁ : (1:ℝ) ≤ radius R T ρ := Nat.one_le_cast.mpr h
  have h₂ : R.val * exp (T-L) ≤ (radius R T ρ : ℝ) + 1 :=
    (radius_lower R hρ).trans (Nat.lt_floor_add_one _).le
  have h₃ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  rw [exp_sub,div_le_div_iff₀ (exp_pos _) R.property,mul_comm _ R.val]
  exact h₂.trans ((show (radius R T ρ : ℝ) + 1 ≤ (radius R T ρ : ℝ) * 2 by
    linarith only [h₁]).trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)))

theorem radius_time (hB : 1 ≤ B) (h : 1 ≤ radius R T ρ)
    (hρ : exp (-L) ≤ ρ) (hρ' : (B:ℝ)^k * ρ ≤ exp L) :
    |-log (Eliminate.sampleMesh R (B^k * radius R T ρ)).val - T| ≤ L + 1 := by
  have hi : radius R T ρ ≤ B^k * radius R T ρ := Nat.le_mul_of_pos_left _ (Nat.pow_pos hB)
  let r := B^k * radius R T ρ
  have hr : 0 < r := h.trans hi
  have hR : 0 < R.val := R.property
  have hr₀ : 0 < (r:ℝ) / R.val := div_pos (Nat.cast_pos.mpr hr) hR
  have h₁ : exp (T-L-1) ≤ (r:ℝ) / R.val :=
    (lower h hρ).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) hR.le)
  have h₂ : (r:ℝ) / R.val ≤ exp (T+L) := by
    rw [div_le_iff₀ hR]
    have hz := (exp_pos _).trans_le hρ
    calc
      _ = (B:ℝ)^k * (radius R T ρ : ℝ) := by rw [← Nat.cast_pow,← Nat.cast_mul]
      _ ≤ (B:ℝ)^k * (R.val * (ρ * exp T)) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
      _ = ((B:ℝ)^k * ρ) * (exp T * R.val) := by ring
      _ ≤ exp L * (exp T * R.val) :=
        mul_le_mul_of_nonneg_right hρ' (mul_nonneg (exp_pos _).le hR.le)
      _ = exp (T+L) * R.val := by rw [exp_add,← mul_assoc,mul_comm (exp L)]
  rw [Eliminate.sampleMesh_val R hr,← log_inv,inv_div]
  change |log ((r:ℝ) / R.val) - T| ≤ L + 1
  rw [abs_le]
  constructor
  · linarith only [(le_log_iff_exp_le hr₀).mpr h₁]
  · linarith only [(log_le_iff_le_exp hr₀).mpr h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
