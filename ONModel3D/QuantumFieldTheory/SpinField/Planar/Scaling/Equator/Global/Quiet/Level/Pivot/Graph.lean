module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Spin
import Mathlib.Tactic.Linarith

/-! A cone condition is enough to separate the two arms of a
rotating graph. On the right the condition grows and on the left
it shrinks. The graph need not be smooth at its other junctions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set

structure Shallow (D : Set ℂ) (R : ℝ) : Prop where
  low : ∀ z : ℂ, ‖z‖ < R → z ∉ D → -‖z‖/4 ≤ z.im
  high : ∀ z : ℂ, ‖z‖ < R → z ∈ D → z.im ≤ ‖z‖/4
  slope : ∀ z : ℂ, ‖z‖ < R → z ∈ D → ∀ y : ℂ, ‖y‖ < R → y ∉ D →
    z.im-y.im ≤ ‖z-y‖/4

def short := Icc (0:ℝ) (1/100)

def swing (D : Set ℂ) (t : ℝ) := spin (-t) ⁻¹' D

theorem swing_zero (D : Set ℂ) : swing D 0 = D := by
  ext z
  rw [swing,mem_preimage,neg_zero,spin_zero]

theorem swing_open {D : Set ℂ} (h : IsOpen D) (t : ℝ) : IsOpen (swing D t) :=
  h.preimage (spin_continuous _)

variable {s t R : ℝ} {z : ℂ} {D : Set ℂ}

theorem horizontal {x : ℂ} (hn : 0 < ‖x‖) (h : |x.im| ≤ ‖x‖/3) :
    x.re < -‖x‖/2 ∨ ‖x‖/2 < x.re := by
  have he : ‖x‖/2 < |x.re| := by
    linarith only [Complex.norm_le_abs_re_add_abs_im x,hn,h]
  rcases lt_abs.mp he with h|h
  · exact .inr h
  exact .inl (by linarith only [h])

theorem mean (hs : s ∈ short) (ht : t ∈ short) (hst : s < t) (z : ℂ) :
    ∃ a : ℝ, |a-z.re| ≤ ‖z‖/100 ∧ (spin (-s) z).im-(spin (-t) z).im = (t-s)*a := by
  obtain ⟨u,hu,he⟩ := spin_mean (neg_lt_neg hst) z
  have h : |u| ≤ 1/100 := abs_le.mpr
    ⟨by linarith only [hu.1,ht.2],by linarith only [hu.2,hs.1]⟩
  rw [neg_sub_neg] at he
  exact ⟨_,(spin_delta_re u z).trans (by
    linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg z)]),he⟩

theorem step_length (hst : s ≤ t) (z : ℂ) :
    ‖spin (-s) z - spin (-t) z‖ ≤ (t-s)*‖z‖ := by
  have h := spin_step (-t) (-s) z
  rwa [neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr hst)] at h

namespace Shallow

variable (h : Shallow D R)

include h

theorem wings (hz : ‖z‖ < R) (hs : s ∈ short) (ht : t ∈ short)
    (h₁ : z ∈ swing D s) (h₂ : z ∉ swing D t) :
    z.re < -‖z‖/2 ∨ ‖z‖/2 < z.re := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (by
    intro he
    subst z
    simp only [swing,mem_preimage,spin,mul_zero] at h₁ h₂
    exact h₂ h₁)
  have hh := h.high _ ((spin_norm (-s) z).trans_lt hz) h₁
  have hl := h.low _ ((spin_norm (-t) z).trans_lt hz) h₂
  rw [spin_norm] at hh hl
  have ha := spin_delta_im (-s) z
  have hb := spin_delta_im (-t) z
  rw [abs_neg,abs_of_nonneg hs.1] at ha
  rw [abs_neg,abs_of_nonneg ht.1] at hb
  refine horizontal hn (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [hl,(abs_le.mp hb).2,mul_le_mul_of_nonneg_right ht.2 hn.le,hn]
  linarith only [hh,(abs_le.mp ha).1,mul_le_mul_of_nonneg_right hs.2 hn.le,hn]

theorem right (hz : ‖z‖ < R) (hs : s ∈ short) (ht : t ∈ short) (hst : s ≤ t)
    (hx : 0 ≤ z.re) (h₁ : z ∈ swing D s) : z ∈ swing D t := by
  rcases hst.eq_or_lt with rfl|hlt
  · exact h₁
  by_contra h₂
  obtain ⟨a,ha,he⟩ := mean hs ht hlt z
  have hd := h.slope _ ((spin_norm (-s) z).trans_lt hz) h₁ _
    ((spin_norm (-t) z).trans_lt hz) h₂
  have hu : a ≤ ‖z‖/4 := (mul_le_mul_iff_right₀ (sub_pos.mpr hlt)).mp
    (by linarith only [he,hd,step_length hst z])
  rcases h.wings hz hs ht h₁ h₂ with h|h <;>
    linarith only [hx,h,(abs_le.mp ha).1,hu,norm_nonneg z]

theorem left (hz : ‖z‖ < R) (hs : s ∈ short) (ht : t ∈ short) (hst : s ≤ t)
    (hx : z.re ≤ 0) (h₁ : z ∈ swing D t) : z ∈ swing D s := by
  rcases hst.eq_or_lt with rfl|hlt
  · exact h₁
  by_contra h₂
  obtain ⟨a,ha,he⟩ := mean hs ht hlt z
  have hd := h.slope _ ((spin_norm (-t) z).trans_lt hz) h₁ _
    ((spin_norm (-s) z).trans_lt hz) h₂
  rw [norm_sub_rev] at hd
  have hu : -‖z‖/4 ≤ a := (mul_le_mul_iff_right₀ (sub_pos.mpr hlt)).mp
    (by linarith only [he,hd,step_length hst z])
  rcases h.wings hz ht hs h₁ h₂ with h|h <;>
    linarith only [hx,h,(abs_le.mp ha).2,hu,norm_nonneg z]

end Shallow
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
