module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Safe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Inverse
import Mathlib.Tactic.Linarith

/-! The two chart changes are regular throughout the active regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Portal (place)
open scoped Pointwise RealInnerProductSpace

variable {a b C h s r j θ : ℝ} {X Y : ℝ → Set ℂ} {g : Chart}
    {F : ℂ} {Q : Portal.Rigid}

theorem transport (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths)
    (ha : a ∈ Ioc 0 (1/10^20:ℝ)) (hw : Wide θ g) (hd : Sweep C h X Y g)
    (he : |radialSize θ g r-r| ≤ 1/1000) (hf : F ∈ sphere (axis g r b) (size g r b))
    (hb : |b| ≤ 1/10^10) (hq : Q (Portal.lift (orbit (θ,r)) F) = place a) :
    Rigid.Safe (Q.trans (turn s))
        (orbit (θ,r) • ball (g.center r) (g.radius r+1/1000)) ∧
      ∀ x : Space, ‖x‖ = 1 → ‖x-north‖ ≤ 6/5 →
        -(99/100:ℝ) ≤ Q.symm x 0 ∧ ∃ z : ℂ, Q (Portal.lift (orbit (θ,r)) z) = x := by
  obtain ⟨hl,hu⟩ := scale ht hr hw he
  have hF := near hr hw hd hf hb
  have ho := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  refine ⟨safe hs ha ho hl hu hF hq,fun x hx hx' => ?_⟩
  have hn : ‖orbit (θ,r) • F‖ ≤ 1 := by
    have hh := dist_triangle F (g.center r) 0
    rw [dist_zero_right,dist_zero_right] at hh
    rw [norm_smul,Real.norm_of_nonneg ho.le]
    have hb' := mul_le_mul_of_nonneg_left
      (hh.trans (add_le_add hF (hw.small r hr))) ho.le
    linarith only [hl,hu,hb']
  have hi := inverse_bound ha hn hq hx'
  exact ⟨hi,recover ho hx (by linarith only [hi])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide
end
