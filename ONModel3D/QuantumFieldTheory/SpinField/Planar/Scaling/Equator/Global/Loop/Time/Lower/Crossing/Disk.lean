module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed fraction of the large disk inherits exponential smallness from an arbitrarily small central disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Metric Real
open Complex.HadamardThreeLines
open scoped Topology

theorem disk_interpolation {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ {f : ℂ → ℂ} {c : ℂ} {A B : ℝ}, DifferentiableOn ℂ f (ball c R) →
      (∀ z ∈ ball c r, ‖f z‖ ≤ exp A) → (∀ z ∈ ball c R, ‖f z‖ ≤ exp B) →
      ∀ z ∈ ball c (R/4), ‖f z‖ ≤ exp (A*(1-θ) + B*θ) := by
  have he : ∀ᶠ l : ℝ in atBot, exp l < r/R :=
    tendsto_exp_atBot.eventually (gt_mem_nhds (div_pos hr hR))
  obtain ⟨l,hl,hl'⟩ := (he.and (eventually_lt_atBot (0:ℝ))).exists
  have hl₁ : l < 1 := hl'.trans zero_lt_one
  have hp := sub_pos.mpr hl₁
  refine ⟨(0-l)/(1-l),div_pos (sub_pos.mpr hl') hp,(div_lt_one hp).mpr (by linarith),?_⟩
  intro f c A B hf ha hb z hz
  let g (w : ℂ) := c + (z-c)*Complex.exp w
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hg' (w : ℂ) : dist (g w) c = dist z c * exp w.re := by
    unfold g
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_exp]
  have hz' : dist z c < R/4 := hz
  have hmd (w : ℂ) (hw : w.re ≤ 1) : g w ∈ ball c R := by
    rw [mem_ball,hg']
    have h₁ := mul_le_mul_of_nonneg_left
      ((exp_le_exp.mpr hw).trans exp_one_lt_three.le) (dist_nonneg (x := z) (y := c))
    linarith only [h₁,hz',hR]
  have hmc : MapsTo g (closure (verticalStrip l 1)) (ball c R) := by
    intro w hw
    apply hmd
    exact closure_minimal (s := verticalStrip l 1) (t := {z : ℂ | z.re ≤ 1})
      (fun _ h => h.2.le) (isClosed_le Complex.continuous_re continuous_const) hw
  have hd : DiffContOnCl ℂ (f ∘ g) (verticalStrip l 1) :=
    (hf.comp hg.differentiableOn hmc).diffContOnCl
  have hB : BddAbove ((norm ∘ (f ∘ g)) '' verticalClosedStrip l 1) := by
    refine ⟨exp B,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hb _ (hmd w hw.2)
  have hleft (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {l}) : ‖(f ∘ g) w‖ ≤ exp A := by
    change w.re = l at hw
    apply ha
    rw [mem_ball,hg',hw]
    have h₁ := mul_lt_mul_of_pos_right (show dist z c < R by linarith) (exp_pos l)
    have h₂ := (lt_div_iff₀ hR).mp hl
    linarith only [h₁,h₂]
  have hright (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {(1:ℝ)}) :
      ‖(f ∘ g) w‖ ≤ exp B :=
    hb _ (hmd w (le_of_eq hw))
  have h₀ : (0:ℂ) ∈ verticalClosedStrip l 1 := ⟨hl'.le,zero_le_one⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip' hl₁ h₀ hd hB hleft hright
  have hg₀ : g 0 = z := by simp [g]
  simpa only [Function.comp_apply,hg₀,Complex.zero_re,← exp_mul,← exp_add] using h

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
