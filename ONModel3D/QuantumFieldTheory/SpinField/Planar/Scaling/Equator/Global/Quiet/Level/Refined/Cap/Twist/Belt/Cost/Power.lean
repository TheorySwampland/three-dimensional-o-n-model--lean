module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Cost.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two dyadic refinements leave enough room for every packet ball. A fixed power price at those spacings is exponential in the dyadic index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost

open Set Metric
open Refined.Cell (strip tile index anchor envelope wide sheets)
open Refined.Boundary (count factor)

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {u a d C r : ℝ} {D : ι → Set ℂ} {c : ℂ}

open Refined.Dyadic (step)
variable {t : ℝ} {N n : ℕ}

theorem scale (ht : 0 < t) (hn : N+2 ≤ n) : 4 * step t n ≤ step t N := by
  have hh : step t n ≤ step t (N+2) :=
    div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ one_le_two hn)
  rw [Dyadic.half,Dyadic.half] at hh
  linarith only [hh]

theorem absorb (hC : 0 < C) (ht : 1 ≤ t) (hn : 1 ≤ n) :
    C * (1/step t n)^35 ≤ ((1+C)*2^35)^n := by
  have hr : 1/step t n ≤ 2^n := by
    rw [step,div_div_eq_mul_div,one_mul]
    exact div_le_self (by positivity) ht
  have h₁ : C ≤ (1+C)^n := by
    have h := pow_le_pow_right₀ (show 1 ≤ 1+C by linarith only [hC]) hn
    rw [pow_one] at h
    linarith only [h]
  have hs := Dyadic.pos (zero_lt_one.trans_le ht) n
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  exact mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost
end
