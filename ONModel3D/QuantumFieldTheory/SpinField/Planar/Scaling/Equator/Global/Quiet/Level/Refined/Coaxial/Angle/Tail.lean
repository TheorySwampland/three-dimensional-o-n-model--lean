module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! At the opposite contact the ray passes before the point. At the polar end the negative ordinate lies inside the shifted part. -/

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

theorem Design.right_sign (d : Design a b U u s t) (v : Sites g r)
    (hχ : χ ∈ Icc (a/1000) (10^6*a))
    (h₀ : |ordinate g r z| ≤ |sin (angle s a + χ)|)
    (h₁ : 0 < ordinate g r z ↔ 0 < sin (angle s a + χ))
    (h₂ : z ∈ half g r s ↔ 0 < sin (s-(angle s a+χ))) :
    z ∉ probe g r b U ∧ (z ∈ stage g r b U s ↔ z ∈ K g r (trail t a b)) := by
  have ha := d.chord
  unfold angle at *
  have hhalf : z ∉ half g r s := by
    have hi := Real.sin_nonneg_of_mem_Icc
      (show -(s-(s-a/10^6+χ)) ∈ Icc 0 π from ⟨by linarith only [hχ.1,ha.1],
        by linarith only [hχ.2,ha.2,ha.1,Real.pi_gt_three]⟩)
    rw [sin_neg,neg_nonneg] at hi
    exact fun h => hi.not_gt (h₂.mp h)
  rw [trail]
  split
  next h =>
    have ht : u ≤ 2*U := d.far.resolve_right (fun hx => by
      linarith only [hx.trans (min_le_right ..),d.small,h,ha.1])
    have hq : s-a/10^6+χ-π ∈ Icc 0 U :=
      ⟨by linarith only [hχ.1,h,d.narrow,ha.1],
        by linarith only [hχ.2,d.mono,d.last,d.small,ht,ha.1]⟩
    have hn := Real.sin_nonneg_of_mem_Icc (show s-a/10^6+χ-π ∈ Icc 0 π from
      ⟨hq.1,by linarith only [hχ.2,d.mono,d.last,ha.1,ha.2,Real.pi_gt_three]⟩)
    have hm := (Real.abs_sin_le_abs (x := s-a/10^6+χ-π)).trans
      ((abs_of_nonneg hq.1).le.trans hq.2)
    rw [sin_sub_pi,neg_nonneg] at hn
    rw [sin_sub_pi,abs_neg] at hm
    exact shoulder_low v d.active
      ⟨(abs_le.mp (h₀.trans hm)).1,le_of_not_gt (fun ho => hn.not_gt (h₁.mp ho))⟩ s
  next h =>
    have hh := d.finish.resolve_left h
    have hi := h₁.mpr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith only [hχ.1,ha.1,d.first])
      (by linarith only [hχ.2,ha.1,d.mono,hh]))
    simpa only [ite_eq_right hhalf] using shoulder_high v d.active d.lower hi s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
