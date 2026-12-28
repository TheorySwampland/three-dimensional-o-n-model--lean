module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A coordinate grid inside the holomorphic polydisk -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Interpolation

open Real

def order (R : ℝ) : ℕ := ⌊R^(1/3:ℝ)⌋₊

def radius (R : ℝ) : ℝ := R^(-(1/4:ℝ))

variable {R N : ℝ}

theorem lower_log (hr : exp (N^200) ≤ R) : N^200 ≤ log R := by
  exact (le_log_iff_exp_le ((exp_pos _).trans_le hr)).mpr hr

theorem log_large (hn : 1000 ≤ N) (hr : exp (N^200) ≤ R) :
    1000*N^2 ≤ log R := by
  have h₁ : 1 ≤ N := by linarith
  have h₂ : N^3 ≤ N^200 := pow_le_pow_right₀ h₁ (by decide)
  linarith only [h₂, lower_log hr, mul_le_mul_of_nonneg_right hn (sq_nonneg N)]

theorem log_linear (hn : 1000 ≤ N) (hr : exp (N^200) ≤ R) :
    1000*N ≤ log R := by
  nlinarith only [log_large hn hr, show N ≤ N^2 from le_self_pow₀ (by linarith) (by decide)]

theorem log_floor (hr : exp (N^200) ≤ R) :
    log R / 3 ≤ order R := by
  have h₁ : 0 < R := (exp_pos _).trans_le hr
  have h₂ : R^(1/3:ℝ) < (order R:ℝ)+1 := Nat.lt_floor_add_one _
  rw [rpow_def_of_pos h₁] at h₂
  linarith only [h₂, add_one_le_exp (log R * (1/3))]

theorem order_pos (hn : 1000 ≤ N) (hr : exp (N^200) ≤ R) :
    0 < order R := by
  have h : 0 < (order R:ℝ) := by linarith only [hn, log_linear hn hr, log_floor hr]
  exact_mod_cast h

theorem radius_bounds (hn : 1000 ≤ N) (hr : exp (N^200) ≤ R) :
    0 < radius R ∧ radius R ≤ 1/2 ∧
    (order R:ℝ) / R ≤ radius R * radius R ∧ 2 * radius R ≤ R^(-(1/5:ℝ)) := by
  have h₁ : 0 < R := (exp_pos _).trans_le hr
  have h₂ : 1 ≤ R := le_trans (one_le_exp_iff.mpr (by positivity)) hr
  have ht : 20 ≤ log R := by linarith only [log_linear hn hr,hn]
  have hpow : 2 ≤ R^(1/20:ℝ) := by
    rw [rpow_def_of_pos h₁]
    linarith only [ht, add_one_le_exp (log R * (1/20))]
  unfold radius
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [rpow_neg h₁.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hpow.trans (rpow_le_rpow_of_exponent_le h₂
      (by norm_num : (1/20:ℝ) ≤ 1/4)))
  · rw [div_le_iff₀ h₁, ← rpow_add h₁, ← rpow_add_one h₁.ne']
    exact (Nat.floor_le (by positivity : 0 ≤ R^(1/3:ℝ))).trans
      (rpow_le_rpow_of_exponent_le h₂ (by norm_num))
  · refine (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ R^(-(1/4:ℝ)))).trans_eq ?_
    rw [← rpow_add h₁, show (1/20:ℝ)+ -(1/4)= -(1/5) by norm_num]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Interpolation
end
