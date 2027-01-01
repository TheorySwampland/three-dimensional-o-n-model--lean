module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Ungated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The auxiliary chord cutoff does not affect the lattice integral
on the whole curvature interval of a late visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Critical Motion
open scoped Topology

theorem raw_gate {b₂ b_x γ C : ℝ} (hC : 0 < C) (hb : 0 < b₂) (hγ : 0 < γ)
    (hd : 2*b₂+2*b_x+γ < 1) :
    ∀ᶠ M : ℝ in atTop, ∀ (F : Frame) (b b₄ b_f b_h t s : ℝ), t ≤ 1 → exp (-(γ*M)) ≤ s →
      let w := Window.shrink b₂ b b₄ b_f C M
      raw F w M b_x b_h t s = ungated F w t s (b_x*M) (exp (-(b_h*M))) := by
  have h₁ := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop
      (show 0 < 1-2*b₂-2*b_x-γ by linarith only [hd]))).const_mul (8 * exp 1 ^ 2)
  have h₂ := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop
      (show 0 < 1-b_x by linarith only [hd,hb,hγ]))).const_mul 2
  rw [mul_zero] at h₁ h₂
  filter_upwards [h₁.eventually_le_const (pow_pos hC 2),h₂.eventually_le_const one_pos]
    with M hm hh F b b₄ b_f b_h t s ht hs
  intro w
  refine raw_eq _ _ _ _ _ _ _ fun u hu x hx y _ hy => moving_one
    ((exp_pos _).trans_le hs) hu hx (show 0 < w.a from mul_pos hC (exp_pos _)) hy ?_ ?_
  · change 8 * exp 1 ^ 2 * exp (-((1-2*b₂-2*b_x-γ)*M)) ≤ C^2 at hm
    change 8 * exp (-M) * (exp t * exp (b_x*M))^2 ≤ s * (C*exp (-b₂*M))^2
    rw [mul_pow,mul_pow]
    have h₃ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr ht) 2)
      (show 0 ≤ 8*exp (-M)*exp (b_x*M)^2 by positivity)
    have he : exp (-M)*exp (b_x*M)^2 =
        exp (-((1-2*b₂-2*b_x-γ)*M))*exp (-(γ*M))*exp (-b₂*M)^2 := by
      simp only [sq,← exp_add]
      congr 1
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ C^2*exp (-b₂*M)^2))
    linarith only [h₃,congrArg (fun z => 8*exp 1^2*z) he,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ exp (-(γ*M))*exp (-b₂*M)^2 by positivity)]
  change 2 * exp (-((1-b_x)*M)) ≤ 1 at hh
  rw [mul_assoc,← exp_add,show -M + b_x*M = -((1-b_x)*M) by ring]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
