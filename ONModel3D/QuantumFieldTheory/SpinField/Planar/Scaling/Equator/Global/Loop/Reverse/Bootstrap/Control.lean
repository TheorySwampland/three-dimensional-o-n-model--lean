module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Removing the auxiliary arm budget

After the tail recursion has closed, the same narrow tests give the
vanishing endpoint and diameter costs for the finite-arm limit. This
time the prior column is narrowed after fixing both endpoint widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Window.Pulse Arm.Slot Arm.Buffer
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Variation.Wedge (budget)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C D M : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Small.vanish (hj : Small S C D (fun _ => 0)) (h : Tube.Box S Λ R)
    (ht : TranslationInvariant S) (hn : Arm.Opening.Narrow Λ R)
    (hc : 0 < C) (hd : 0 < D) : Tips S ∧ Slit S := by
  constructor
  · intro δ hδ
    have hb := h.positive {0}
    have hk : 0 < cost C (S {0}) D := by unfold cost; positivity
    obtain ⟨l,hl,hu,hp⟩ := width hk hδ (by positivity : (0:ℝ) < min δ (1/90000))
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
    refine ⟨l,hl,h₁,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have h₃ := hj r hr
    simp only [add_zero,mul_one] at h₃
    exact (tip h₃ h.submod h.exterior (h.site ht) hc hd hr hl h₂
      (by linarith only [mul_le_mul_of_nonneg_right h₂ hr.le,hr])).trans hp
  intro l hl hu ε hε
  obtain ⟨e,he,hb⟩ := hj.slit h ht hn hc hd (fun _ _ => le_rfl) l ⟨hl,hu⟩ ε hε
  exact ⟨e,he.1,he.2,by simpa only [add_zero,mul_one] using hb⟩

theorem small_steps (hν : IsFreeBoundaryState betaChi ν) (h : FlatPrice (entropy ν))
    (hr : Recurrence (entropy ν)) :
    ∃ C > (0:ℝ), ∃ D > (0:ℝ), Small (entropy ν) C D (fun _ => 0) := by
  obtain ⟨A,ha,ha'⟩ := arm_bound hν h hr
  obtain ⟨B,hb,hb'⟩ := bound hν hr
  obtain ⟨C,hc,D,hd,h⟩ := h
  have hs := Plane.strip hν
  have ht : Thin (entropy ν) (2*C*(1+(A+B))) D (fun _ => 0) := by
    intro E he he' h₁ h₂
    have h₃ : E.e ≤ E.R / 1000 := by linarith only [(div_le_iff₀ he).mp h₁]
    have h₄ : 0 < 8*E.R/5 := by positivity
    have h₅ : peak (entropy ν) (8*E.R/5) ≤ A :=
      peak_le h₄ fun r hu => ha' r hu.1
    have h₆ := future_le hb hb' h₄
    rw [Flat.reading_eq hs.translate (by linarith only [he,h₃]),add_zero,mul_one]
    refine (mul_le_mul_of_nonneg_left (h E.R h₂ _ he' h₃) zero_le_two).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (add_le_add h₅ h₆)) (by positivity)) (sqrt_nonneg _)
  exact ⟨_,by positivity,_,by positivity,ht.small hs.submod (Plane.box hν).exterior
    (by positivity) (fun _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)⟩

theorem control (hν : IsFreeBoundaryState betaChi ν) (h : FlatPrice (entropy ν))
    (hr : Recurrence (entropy ν)) :
    Tips (entropy ν) ∧ Slit (entropy ν) ∧ Arm.Sublinear (entropy ν) ∧ Arm.Fine (entropy ν) := by
  obtain ⟨_,hc,_,hd,hj⟩ := small_steps hν h hr
  obtain ⟨_,_,hk,_,hw⟩ := Prior.rectangle
  have hb := Plane.box hν
  have hs := Plane.strip hν
  obtain ⟨h₁,h₂⟩ := hj.vanish hb hs.translate Arm.Opening.Guard.narrow_layer hc hd
  exact ⟨h₁,h₂,(coarse hs.submod hb.exterior h₁ h₂).sublinear hs hb hw hk,
    fine hs.submod hb.exterior h₁ h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
