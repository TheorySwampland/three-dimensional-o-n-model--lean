module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Neck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both tips force the polar angle onto prescribed sides of the moving sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Refined.Stack
open Stack.Portal (place Rigid)
open scoped RealInnerProductSpace

variable {E C β θ a b U u s t ε r χ : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}
    {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {z : ℂ}

theorem Packet.pin (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hr : r ∈ widths) (hz : Phase.inBand g r b z)
    {j : ℝ} (hj : |j| = a) (hd : ‖physical θ Q r z - near a j‖ < a/10^30) :
    ∃ χ : ℝ, |χ| ≤ 10^6*a ∧
      |ordinate g r z| ≤ |sin (angle s a+χ)| ∧
      (0 < ordinate g r z ↔ 0 < sin (angle s a+χ)) ∧
      (z ∈ Stack.half g r s ↔ 0 < sin (s-(angle s a+χ))) ∧
      (j = -a → |χ| ≤ a/10^8) ∧ (j = a → a/1000 ≤ χ) := by
  have ha := h.chord.1
  have hj' := abs_le.mp hj.le
  have ht : ‖near a j - place a‖ ≤ 2*a := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),coords,near,place]
    simp only [PiLp.sub_apply,triple_zero,triple_one,triple_two,sub_self,sub_neg_eq_add]
    have hh := pow_le_pow_left₀ (by linarith only [hj'.1] : 0 ≤ j+a)
      (by linarith only [hj'.2] : j+a ≤ 2*a) 2
    linarith only [hh]
  have hm := h.band_near hr hz ((norm_sub_le_norm_sub_add_norm_sub _ (near a j) _).trans
    (by linarith only [ht,hd,ha]))
  obtain ⟨χ,hχ,hc,h₀,h₁,h₂⟩ := Phase.phase (sites h.move h.wide hr)
    ⟨ha,by linarith only [h.chord.2]⟩ ⟨h.active,by linarith only [h.thin,h.active]⟩
    h.toDesign.lead_size hz (φ := angle s a) hm
  let x := physical θ Q r (walk g r s a b χ)
  have hv : ‖x - near a j‖ ≤ a/10^20 := by
    have hh := h.forward hr z (walk g r s a b χ)
    rw [norm_sub_rev] at hh
    change ‖x - physical θ Q r z‖ ≤ 3*dist z (walk g r s a b χ) at hh
    change dist z (walk g r s a b χ) ≤ 10*b at hc
    exact (norm_sub_le_norm_sub_add_norm_sub _ (physical θ Q r z) _).trans
      (by linarith only [hh,hc,h.thin,hd,ha])
  have he : |x 1 - j| ≤ a/10^20 := (component _ _).trans hv
  have hk := h.displacement hr hχ
  change |χ| ≤ 1000*|x 1+a| ∧ (0 < x 1+a → x 1+a ≤ 1000*χ) at hk
  refine ⟨χ,hχ,h₀,h₁,h₂ s,?_,?_⟩
  · intro e
    rw [e,sub_neg_eq_add] at he
    linarith only [hk.1,he,ha]
  intro e
  rw [e] at he
  have he' := (abs_le.mp he).1
  linarith only [he',ha,hk.2 (by linarith only [he',ha])]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
