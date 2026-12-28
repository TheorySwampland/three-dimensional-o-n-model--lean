module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Definition

/-! When the displacement halves, the rejected mass from the
preceding layer fits the new quota. The remaining time costs
form a geometric series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open NonGaussian
open Twist.Row.Retain (Arrival)

variable {κ C M W γ : ℝ}

def total (κ C : ℝ) := C / (1 - (2:ℝ)^(-κ))

theorem ratio (hκ : 0 < κ) : (2:ℝ)^(-κ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hκ)

theorem total_pos (hκ : 0 < κ) (hC : 0 < C) : 0 < total κ C :=
  div_pos hC (sub_pos.mpr (ratio hκ))

theorem cost_le (hκ : 0 < κ) (hC : 0 ≤ C) : C ≤ total κ C := by
  rw [total,le_div_iff₀ (sub_pos.mpr (ratio hκ))]
  exact mul_le_of_le_one_right hC (sub_le_self _ (by positivity))

theorem next_cost (hκ : 0 < κ) (C M Y : ℝ) (t : ℕ) :
    C * ((2:ℝ)^t)^(-κ) * M * Y + total κ C * ((2:ℝ)^(t+1))^(-κ) * M * Y =
      total κ C * ((2:ℝ)^t)^(-κ) * M * Y := by
  have h : total κ C * (1-(2:ℝ)^(-κ)) = C :=
    div_mul_cancel₀ C (sub_pos.mpr (ratio hκ)).ne'
  rw [pow_succ (2:ℝ) t,Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ = (C + total κ C * (2:ℝ)^(-κ)) * ((2:ℝ)^t)^(-κ) * M * Y := by ring
    _ = _ := by rw [show C + total κ C * (2:ℝ)^(-κ) = total κ C by linarith only [h]]

theorem next_mass (hγ : γ ≤ 1) (hW : 0 ≤ W) (S : Arrival) (k t : ℕ) :
    W/2 * ((2:ℝ)^k)^3 * ((2:ℝ)^t)^(-γ) * S.row k ≤
      W * ((2:ℝ)^k)^3 * ((2:ℝ)^(t+1))^(-γ) * S.row k := by
  have hy : 0 ≤ S.row k := Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..
  have h : (2:ℝ)⁻¹ ≤ (2:ℝ)^(-γ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hγ)
  rw [pow_succ (2:ℝ) t,Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
end
