module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Dyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single dyadic level grows like exp(γ L²), with γ small enough
for the operator cost. Its reciprocal controls radial interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter Set Real
open scoped Topology

variable {d L B γ : ℝ} {N : ℕ}

open Cone (level fee)

def rate (d : ℝ) := 1/(8*(1+d))

def index (d L : ℝ) : ℕ := ⌊rate d * L^2 / log 2⌋₊

theorem rate_pos (hd : 0 ≤ d) : 0 < rate d := by
  unfold rate
  positivity

theorem rate_cost (hd : 0 ≤ d) : rate d * d ≤ 1/8 := by
  rw [rate,div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem rate_error (hd : 0 ≤ d) (hN : 16*(1+d) ≤ N) : rate d * (d-N) ≤ -(3/2) := by
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hd,hN]

theorem bracket (hd : 0 ≤ d) (L : ℝ) :
    exp (rate d*L^2) ≤ level (index d L) ∧ level (index d L) ≤ 2*exp (rate d*L^2) := by
  have hp := log_pos (show (1:ℝ)<2 by norm_num)
  have hg := rate_pos hd
  have h₁ : rate d * L^2 < (index d L + 1 : ℝ) * log 2 :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h₂ : (index d L : ℝ) * log 2 ≤ rate d * L^2 :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have he : level (index d L) = 2*exp ((index d L:ℝ)*log 2) := by
    rw [exp_natCast_mul,exp_log two_pos,level]
  rw [he]
  constructor
  · have hh := exp_lt_exp.mpr h₁
    rw [add_mul,one_mul,exp_add,exp_log two_pos,mul_comm _ (2:ℝ)] at hh
    exact hh.le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) zero_le_two

theorem inverse_price (hd : 0 ≤ d) (hB : 0 ≤ B) (L : ℝ) :
    fee B d * (1/2:ℝ)^(index d L) ≤ 2*fee B d * exp (-rate d*L^2) := by
  have hf : 0 ≤ fee B d := by unfold fee; positivity
  rw [mul_comm 2,mul_assoc,neg_mul,exp_neg]
  apply mul_le_mul_of_nonneg_left _ hf
  rw [one_div,inv_pow]
  have hu := one_div_le_one_div_of_le (exp_pos _) (bracket hd L).1
  rw [one_div,one_div,level,mul_inv_rev] at hu
  calc
    _ = 2 * (((2:ℝ)^index d L)⁻¹ * 2⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
