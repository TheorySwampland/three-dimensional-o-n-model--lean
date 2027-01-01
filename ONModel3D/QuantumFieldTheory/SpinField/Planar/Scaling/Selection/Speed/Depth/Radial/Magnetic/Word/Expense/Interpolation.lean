module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Conditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An arbitrary absolute precision and one crude higher moment suffice to recover the sharp price. This interpolation also covers order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Finset TreeJet WordJet PowerSeries
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {P : Kernel Ω I} {V : Kernel Ω J}
    {k n p : ℕ} {γ δ η M H X Z : ℝ} {f : I → Direction} {g : J → Direction}

def loss (Z : ℝ) (p : ℕ) := (Z^(2*p+2))⁻¹

theorem loss_pos (hZ : 1 ≤ Z) (p : ℕ) : 0 < loss Z p := by
  unfold loss
  positivity

theorem loss_bound (hZ : 1 ≤ Z) (p : ℕ) : loss Z p * Z^2 ≤ 1 := by
  rw [loss,inv_mul_le_iff₀ (by positivity),mul_one]
  exact pow_le_pow_right₀ hZ (by omega)

theorem loss_paid (hZ : 1 ≤ Z) (p : ℕ) : 2*Z^(2*p)*(Z*loss Z p) ≤ 2 := by
  rw [loss,← mul_assoc,mul_inv_le_iff₀ (by positivity),mul_assoc 2,
    ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ (by omega)) (by norm_num)

theorem interpolate {z u e : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (he : 0 ≤ e)
    (ha : z ≤ u+e) (hZ : 1 ≤ Z) (p : ℕ) :
    z^p ≤ 2^p*u^p + 1 + z^(2*p)/Z^(2*p) + 2*Z^(2*p)*e := by
  have h₁ : 0 ≤ z^(2*p)/Z^(2*p) := by positivity
  have h₂ : 0 ≤ 2*Z^(2*p)*e := by positivity
  have h₃ : 0 ≤ 2^p*u^p := by positivity
  by_cases h : z ≤ 2*u
  · have hh := pow_le_pow_left₀ hz h p
    rw [mul_pow] at hh
    linarith only [hh,h₁,h₂]
  by_cases h' : z ≤ 1
  · have hh := pow_le_pow_left₀ hz h' p
    rw [one_pow] at hh
    linarith only [hh,h₁,h₂,h₃]
  by_cases h'' : Z^2 ≤ z
  · have hh : z^p ≤ z^(2*p)/Z^(2*p) := by
      rw [le_div_iff₀ (by positivity),pow_mul Z,two_mul p,pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h'' p)
        (pow_nonneg hz _)
    linarith only [hh,h₂,h₃]
  have hh : z^p ≤ 2 * Z^(2*p) * e := by
    refine (pow_le_pow_left₀ hz (not_le.mp h'').le p).trans ?_
    rw [← pow_mul,mul_comm (2:ℝ),mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith only [h,h',ha])
  linarith only [hh,h₁,h₃]

theorem sum_interpolate {q z u e : Y → ℝ} (hq : ∀ o, 0 ≤ q o)
    (ht : ∑ o, q o = 1) (hz : ∀ o, 0 ≤ z o) (hu : ∀ o, 0 ≤ u o)
    (he : ∀ o, 0 ≤ e o) (ha : ∀ o, z o ≤ u o + e o) (hZ : 1 ≤ Z) (hX : 8 ≤ X)
    (hr : (∑ o, q o*z o^(2*p)) ≤ Z^(2*p) * X)
    (hs : (∑ o, q o*u o^p) ≤ (X^4)^p * X)
    (hd : (∑ o, q o*e o) ≤ Z*loss Z p) :
    (∑ o, q o*z o^p) ≤ X^(5*p+2) := by
  have hx : 1 ≤ X := by linarith only [hX]
  have h₁ : (2:ℝ)^p * (∑ o, q o*u o^p) ≤ X^(5*p+1) := by
    refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [hX] :
      (2:ℝ) ≤ X) p) hs (sum_nonneg fun o _ => mul_nonneg (hq o)
        (pow_nonneg (hu o) _)) (by positivity)).trans_eq ?_
    rw [← pow_mul,← mul_assoc,← pow_add,pow_succ]
    congr 2
    omega
  have h₂ : (∑ o, q o*z o^(2*p))/Z^(2*p) ≤ X :=
    (div_le_iff₀ (by positivity)).mpr (hr.trans_eq (mul_comm ..))
  have h₃ := (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 2*Z^(2*p))).trans (loss_paid hZ p)
  refine (sum_le_sum (s := univ) fun o _ => mul_le_mul_of_nonneg_left
    (interpolate (hz o) (hu o) (he o) (ha o) hZ p) (hq o)).trans ?_
  simp only [mul_add,mul_one,← mul_div_assoc,mul_left_comm (q _) ((2:ℝ)^p),
    mul_left_comm (q _) (2*Z^(2*p)),sum_add_distrib,← mul_sum,← sum_div,ht]
  have hb : X ≤ X^(5*p+1) := le_self_pow₀ hx (by omega)
  have hc := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ X^(5*p+1))
  rw [show 5*p+2 = (5*p+1)+1 by omega,pow_succ]
  linarith only [h₁,h₂,h₃,hb,hc,hX]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
