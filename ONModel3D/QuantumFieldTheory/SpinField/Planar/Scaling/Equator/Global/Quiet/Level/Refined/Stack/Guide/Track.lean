module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Relay
import Mathlib.Tactic.Linarith

/-! A fixed direction in the moving chart has a unique continuous
preimage on the original plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Portal (place)
open scoped Pointwise RealInnerProductSpace

variable {a b C h s r j θ : ℝ} {X Y : ℝ → Set ℂ} {g : Chart}
    {F : ℂ} {Q : ℝ → Portal.Rigid}
    {E ε c : ℝ} {f : ℝ → ℂ} {t v m n : ℝ → ℝ} {x : Space}

theorem unique {A : Portal.Rigid} {o : ℝ} (ho : 0 < o) {z w : ℂ}
    (he : A (Portal.lift o z) = A (Portal.lift o w)) : z = w :=
  (smul_right_injective _ ho.ne') (Pivot.stereo_injective (A.injective he))

private theorem reverse_continuous (h : Portal.View E θ a ε g b c f Q t v m n)
    (hx : ‖x‖ = 1) : ContinuousOn (fun r => (Q r).symm x) widths := by
  have hh : LipschitzOnWith ⟨|E|,abs_nonneg E⟩ (fun r => (Q r).symm x) widths := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun r hr s hs => ?_
    have hk := h.motion r hr s hs ((Q r).symm x)
    rw [(Q r).apply_symm_apply,(Q r).symm.norm_map,hx,mul_one] at hk
    rw [dist_eq_norm,← (Q s).norm_map,map_sub,(Q s).apply_symm_apply,norm_sub_rev,
      Real.dist_eq]
    exact hk.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  exact hh.continuousOn

private theorem project_continuous {y : ℝ → Space} (hy : ContinuousOn y widths)
    (ho : ∀ r ∈ widths, -1 < y r 0) : ContinuousOn (fun r => drop (y r)) widths := by
  have hc (i : Fin 3) : ContinuousOn (fun r => y r i) widths :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hy
  have hd (i : Fin 3) : ContinuousOn (fun r => 2 * y r i / (1 + y r 0)) widths :=
    (continuousOn_const.mul (hc i)).div (continuousOn_const.add (hc 0))
      fun r hr => ne_of_gt (by linarith only [ho r hr])
  have h₁ := Complex.continuous_ofReal.comp_continuousOn (hd 1)
  have h₂ := Complex.continuous_ofReal.comp_continuousOn (hd 2)
  exact (h₁.add (h₂.mul (continuousOn_const (c := Complex.I)))).congr
    fun r _ => (Complex.re_add_im (drop (y r))).symm

theorem track (ht : θ ∈ belt) (h : Portal.View E θ a ε g b c f Q t v m n)
    (ho : ∀ r ∈ widths, -1 < (Q r).symm x 0) (hx : ‖x‖ = 1) :
    ∃ z : ℝ → ℂ, ContinuousOn z widths ∧
      ∀ r ∈ widths, Q r (Portal.lift (orbit (θ,r)) (z r)) = x := by
  have hp (r) (hr : r ∈ widths) := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hc : ContinuousOn (fun r => orbit (θ,r)) widths := by
    have hn : ∀ r ∈ widths, cos r + cos θ ≠ 0 := by
      intro r hr hh
      have h' := hp r hr
      change 0 < 2*sin θ/(cos r+cos θ) at h'
      rw [hh,div_zero] at h'
      exact lt_irrefl _ h'
    change ContinuousOn (fun r => 2*sin θ/(cos r+cos θ)) widths
    exact (continuousOn_const (c := 2*sin θ)).div
      (continuous_cos.continuousOn.add (continuousOn_const (c := cos θ))) hn
  refine ⟨fun r => (orbit (θ,r))⁻¹ • drop ((Q r).symm x),
    (hc.inv₀ fun r hr => (hp r hr).ne').smul
      (project_continuous (reverse_continuous h hx) ho),?_⟩
  intro r hr
  rw [Portal.lift,smul_inv_smul₀ (hp r hr).ne',
    onto (by rw [(Q r).symm.norm_map,hx]) (ho r hr),(Q r).apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide
end
