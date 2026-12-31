module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Envelope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The distance to a pair of opposite contacts controls the signed transverse coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C h U : ℝ} {z : ℂ} {X Y : ℝ → Set ℂ}

open Bow.Fan (reach side direction)
open scoped RealInnerProductSpace


structure Sites (g : Chart) (r : ℝ) : Prop where
  size : g.radius r ∈ Icc (2/25:ℝ) (1/2)
  start : dist (g.start r) (g.center r) = g.radius r
  finish : dist (g.finish r) (g.center r) = g.radius r
  opposite : dist (g.start r) (g.finish r) = 2*g.radius r

theorem sites (s : Sweep C β X Y g) (w : Wide θ g) (hr : r ∈ widths) : Sites g r :=
  ⟨w.size r hr,(s.rim r hr).start,(s.rim r hr).finish,w.diameter r hr⟩

namespace Sites

variable (v : Sites g r)
include v

theorem pos : 0 < g.radius r := (by norm_num : (0:ℝ) < 2/25).trans_le v.size.1

theorem antipodal : g.finish r - g.center r = -(g.start r - g.center r) := by
  have h₁ := v.start
  have h₂ := v.finish
  have h₃ := v.opposite
  rw [dist_comm,dist_eq_norm,show g.finish r - g.start r =
    (g.finish r - g.center r)-(g.start r - g.center r) by abel] at h₃
  rw [dist_eq_norm] at h₁ h₂
  have hd := congrArg (fun t : ℝ => t^2) h₃
  rw [norm_sub_sq_real,h₁,h₂] at hd
  have hh : ‖(g.finish r - g.center r)+(g.start r - g.center r)‖^2 = 0 := by
    rw [norm_add_sq_real,h₁,h₂]
    linarith only [hd]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))

theorem normal_norm : ‖normal g r‖ = 1 := normal_unit v.pos v.start

theorem ray_norm : ‖ray g r‖ = 1 := ray_unit v.pos v.start

theorem decompose (z : ℂ) :
    ⟪ray g r,z - g.center r⟫^2 + ordinate g r z^2 = dist z (g.center r)^2 := by
  let w := z - g.center r
  have h := congrArg (fun a : ℝ => a^2) v.ray_norm
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  rw [ordinate,normal_eq,dist_eq_norm]
  change ⟪ray g r,w⟫^2 + ⟪Complex.I * ray g r,w⟫^2 = ‖w‖^2
  simp only [real_inner_eq_re_inner ℂ,RCLike.inner_apply,RCLike.re_eq_complex_re,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.conj_re,
    Complex.conj_im,Complex.sq_norm,Complex.normSq_apply]
  linear_combination (w.re^2+w.im^2) * h

theorem product (z : ℂ) :
    (dist z (g.start r) * dist z (g.finish r))^2 =
      level g r z ^ 2 + (2*g.radius r*ordinate g r z)^2 := by
  have hp := v.start
  rw [dist_eq_norm] at hp
  have h₁ : g.start r - g.center r = g.radius r • ray g r :=
    (smul_inv_smul₀ v.pos.ne' _).symm
  have h₂ := v.decompose z
  rw [dist_eq_norm] at h₂
  rw [level,dist_eq_norm,dist_eq_norm,dist_eq_norm,
      show z - g.start r = z - g.center r - (g.start r - g.center r) by abel,
      show z - g.finish r = z - g.center r - (g.finish r - g.center r) by abel,
      v.antipodal,sub_neg_eq_add,mul_pow,norm_sub_sq_real,norm_add_sq_real,hp,h₁,
      real_inner_smul_right,real_inner_comm]
  linear_combination -4*g.radius r^2*h₂

theorem side_iff (z : ℂ) :
    z ∈ side (g.center r) (g.start r) (g.finish r) ↔ 0 < ordinate g r z := by
  have h₁ : direction (g.center r) (g.start r) = ray g r := by
    rw [direction,← dist_eq_norm,v.start,ray]
  have h₂ : direction (g.center r) (g.finish r) = -ray g r := by
    rw [direction,← dist_eq_norm,v.finish,v.antipodal,smul_neg,ray]
  have h₃ (w : ℂ) : ((w-ray g r)*conj (-ray g r - ray g r)).im =
      -2*⟪normal g r,w⟫ := by
    rw [normal_eq,real_inner_eq_re_inner ℂ,RCLike.inner_apply,RCLike.re_eq_complex_re]
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.conj_re,
      Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im]
    ring
  simp only [side,Edge.arc,mem_ofPred_eq,h₁,h₂,h₃,ordinate]
  rw [direction,real_inner_smul_right]
  by_cases he : z = g.center r
  · simp [he]
  have hp := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  rw [neg_mul,neg_lt_zero,mul_pos_iff_of_pos_left two_pos,mul_pos_iff_of_pos_left hp]

end Sites

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
