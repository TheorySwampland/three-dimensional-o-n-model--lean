module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signs of the null coordinates specify whether both factors
have the past phase, both have the future phase, or the phases cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

open Critical QFTInfra.Foundation Complex Filter Set
open Projection (phaseFactor)
open Projection.Inversion (orderedKernel orderPhase plane interval)
open UniqueCFT.Diamond (minkowski)
open scoped Real Topology ComplexConjugate

variable {Δ t : ℝ} {x y : Point 2}

private def half (Δ : ℝ) := Complex.exp (-(π : ℂ) / 2 * Δ * I)

private def signPhase (Δ t : ℝ) : ℂ := if 0 < t then half Δ else conj (half Δ)

private theorem half_square (Δ : ℝ) : half Δ * half Δ = phaseFactor Δ := by
  rw [half, phaseFactor, ← Complex.exp_add]
  congr 1
  ring

private theorem half_cancel (Δ : ℝ) : half Δ * conj (half Δ) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq]
  simp [half, norm_exp]

private theorem null_power (Δ : ℝ) (ht : t ≠ 0) :
    ((t : ℂ) * I) ^ ((-Δ : ℝ) : ℂ) =
      signPhase Δ t * (|t| ^ (-Δ) : ℝ) := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · have ha : 0 < -t := neg_pos.mpr hn
    have he : (t : ℂ) * I = ((-t : ℝ) : ℂ) * (-I) := by simp
    rw [he, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr ha.ne') (neg_ne_zero.mpr I_ne_zero)),
      log_ofReal_mul ha (neg_ne_zero.mpr I_ne_zero), log_neg_I, signPhase,
      ite_eq_right (not_lt.mpr hn.le), abs_of_neg hn, Real.rpow_def_of_pos ha,
      half, ← exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_div₀, map_neg, map_ofNat, conj_ofReal, conj_I]
    push_cast
    ring
  · rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hp.ne') I_ne_zero),
      log_ofReal_mul hp I_ne_zero, log_I, signPhase, ite_eq_left hp,
      abs_of_pos hp, Real.rpow_def_of_pos hp, half, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private theorem phases (Δ : ℝ) (hn : minkowski (x - y) (x - y) ≠ 0) :
    signPhase Δ (x 0 - y 0 + ‖plane (x - y)‖) *
      signPhase Δ (x 0 - y 0 - ‖plane (x - y)‖) = orderPhase Δ x y := by
  let r := ‖plane (x - y)‖
  let a := x 0 - y 0 + r
  let b := x 0 - y 0 - r
  have hr : 0 ≤ r := norm_nonneg _
  rw [factorization] at hn
  have ha : a ≠ 0 := left_ne_zero_of_mul hn
  have hb : b ≠ 0 := right_ne_zero_of_mul hn
  rw [orderPhase, factorization]
  change signPhase Δ a * signPhase Δ b =
    if 0 < a * b then if x 0 < y 0 then conj (phaseFactor Δ) else phaseFactor Δ else 1
  rcases lt_or_gt_of_ne ha with h₁ | h₁
  · have h₂ : b < 0 := by unfold a at h₁; unfold b; linarith only [h₁, hr]
    have hx : x 0 < y 0 := by unfold a at h₁; linarith only [h₁, hr]
    rw [signPhase, signPhase, ite_eq_right h₁.not_gt, ite_eq_right h₂.not_gt,
      ite_eq_left (mul_pos_of_neg_of_neg h₁ h₂), ite_eq_left hx, ← map_mul, half_square]
  rcases lt_or_gt_of_ne hb with h₂ | h₂
  · rw [signPhase, signPhase, ite_eq_left h₁, ite_eq_right h₂.not_gt,
      ite_eq_right (mul_neg_of_pos_of_neg h₁ h₂).not_gt, half_cancel]
  have hx : ¬x 0 < y 0 := by unfold b at h₂; linarith only [h₂, hr]
  rw [signPhase, signPhase, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (mul_pos h₁ h₂),
    ite_eq_right hx, half_square]

theorem kernel_zero (Δ c : ℝ) (hn : minkowski (x - y) (x - y) ≠ 0) :
    kernel Δ c 0 x y = orderedKernel Δ c x y := by
  have hp := phases Δ hn
  rw [factorization] at hn
  rw [kernel, wave, ofReal_zero, zero_add, ← add_mul, ← sub_mul, ← ofReal_add, ← ofReal_sub,
    null_power Δ (left_ne_zero_of_mul hn), null_power Δ (right_ne_zero_of_mul hn),
    orderedKernel, ← hp, factorization, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    ofReal_mul, ofReal_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
end
