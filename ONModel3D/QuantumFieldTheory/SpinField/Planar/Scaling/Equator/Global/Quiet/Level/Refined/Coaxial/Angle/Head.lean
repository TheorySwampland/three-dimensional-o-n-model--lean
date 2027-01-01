module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! At the first contact the small angular displacement places the dividing ray after the point. -/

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

open scoped Classical

theorem Design.left_sign (d : Design a b U u s t) (v : Sites g r)
    (hχ : |χ| ≤ a/10^8)
    (h₀ : |ordinate g r z| ≤ |sin (angle s a + χ)|)
    (h₁ : 0 < ordinate g r z ↔ 0 < sin (angle s a + χ))
    (h₂ : z ∈ half g r s ↔ 0 < sin (s-(angle s a+χ))) :
    z ∉ probe g r b U ∧ (z ∈ stage g r b U s ↔ z ∈ K g r (lead s a b)) := by
  have ha := d.chord
  have he := abs_le.mp hχ
  unfold angle at *
  have hhalf := h₂.mpr (Real.sin_pos_of_pos_of_lt_pi
    (by linarith only [ha.1,he.2]) (by linarith only [ha.2,he.1,Real.pi_gt_three]))
  rw [lead]
  split
  next h =>
    have ht : u ≤ 2*U := d.far.resolve_right (fun hx => by
      linarith only [hx.trans (min_le_left ..),d.small,h,ha.1])
    have hq : |s - a/10^6 + χ| ≤ U :=
      abs_le.mpr ⟨by linarith only [he.1,d.first,d.small,ht,ha.1],
        by linarith only [he.2,h,d.small,ht,ha.1]⟩
    have hn : sin (s-a/10^6+χ) ≤ 0 := by
      have hi := Real.sin_nonneg_of_mem_Icc
        (show -(s-a/10^6+χ) ∈ Icc 0 π from ⟨by linarith only [h,he.2,ha.1],
          by linarith only [he.1,ha.2,d.first,Real.pi_gt_three]⟩)
      rwa [sin_neg,neg_nonneg] at hi
    exact shoulder_low v d.active
      ⟨(abs_le.mp (h₀.trans (Real.abs_sin_le_abs.trans hq))).1,
       le_of_not_gt (fun ho => hn.not_gt (h₁.mp ho))⟩ s
  next h =>
    have hh := d.start.resolve_left h
    have hi := h₁.mpr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith only [he.1,ha.1,hh])
      (by linarith only [he.2,ha.1,d.mono,d.last]))
    simpa only [ite_eq_left hhalf] using shoulder_high v d.active d.lower hi s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
