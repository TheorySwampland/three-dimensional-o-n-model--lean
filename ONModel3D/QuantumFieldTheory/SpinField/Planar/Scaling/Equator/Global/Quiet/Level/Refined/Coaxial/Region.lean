module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Neck
import Mathlib.Tactic.Linarith

/-! A small error in the supporting equations leaves the order of the two envelope circles unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace

variable {a h j r s t u v y ξ η τ ε b : ℝ} {x : Space}

def scale (a : ℝ) (x : Space) := size a x / 10^8

def Low (a t : ℝ) (x : Space) := t * gap a x - scale a x < x 2

def High (a t : ℝ) (x : Space) := x 2 ≤ t * gap a x + scale a x

def layer (a t : ℝ) (x : Space) := t * gap a x < x 2

def Band (a t : ℝ) (x : Space) := Low a t x ∧ High a t x

def slopeRange := Icc (1:ℝ) 3

theorem scale_nonneg (a : ℝ) (x : Space) : 0 ≤ scale a x :=
  div_nonneg (size_nonneg a x) (by norm_num)

theorem band_bounds (ht : t ∈ slopeRange) (h : Band a t x) :
    |x 2| ≤ 4*|gap a x| ∧ |gap a x| ≤ 2*|x 2| := by
  have hp := zero_lt_one.trans_le ht.1
  have hv : |x 2 - t*gap a x| ≤ scale a x :=
    abs_le.mpr ⟨by linarith only [show t * gap a x - scale a x < x 2 from h.1],
      by linarith only [show x 2 ≤ t * gap a x + scale a x from h.2]⟩
  have h₁ := abs_sub_abs_le_abs_sub (x 2) (t*gap a x)
  have h₂ := abs_sub_abs_le_abs_sub (t*gap a x) (x 2)
  rw [abs_sub_comm] at h₂
  rw [abs_mul,abs_of_pos hp] at h₁ h₂
  unfold scale size at hv
  constructor <;> linarith only [h₁,h₂,hv,abs_nonneg (x 2),abs_nonneg (gap a x),
    mul_le_mul_of_nonneg_right ht.1 (abs_nonneg (gap a x)),
    mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (gap a x))]

theorem band_gap (ht : t ∈ slopeRange) (h : Band a t x) : gap a x ≠ 0 := by
  have hh := (band_bounds ht h).1
  obtain ⟨hl,hu⟩ := h
  unfold Low at hl
  unfold High at hu
  intro he
  have hx : x 2 = 0 := abs_nonpos_iff.mp (by simpa [he] using hh)
  simp [he,hx,scale,size] at hl

theorem band_scale (ht : t ∈ slopeRange) (h : Band a t x) :
    scale a x ≤ |gap a x|/10^6 := by
  unfold scale size
  linarith only [(band_bounds ht h).1,abs_nonneg (gap a x)]

theorem band_neg (ht : t ∈ slopeRange) (h : Band a t x) (hd : gap a x < 0)
    (hu : t + 1/1000 ≤ u) (hv : v + 1/1000 ≤ t) :
    layer a u x ∧ ¬ layer a v x ∧ x 2 < 0 := by
  have hs := band_scale ht h
  rw [abs_of_neg hd] at hs
  obtain ⟨h₁,h₂⟩ := h
  unfold Low at h₁
  unfold High at h₂
  unfold layer
  exact ⟨by linarith only [hs,h₁,hd,mul_le_mul_of_nonpos_right hu hd.le],
    not_lt.mpr (by linarith only [hs,h₂,hd,mul_le_mul_of_nonpos_right hv hd.le]),
    by linarith only [hs,h₂,hd,mul_le_mul_of_nonpos_right ht.1 hd.le]⟩

theorem band_pos (ht : t ∈ slopeRange) (h : Band a t x) (hd : 0 < gap a x)
    (hu : t + 1/1000 ≤ u) (hv : v + 1/1000 ≤ t) :
    ¬ layer a u x ∧ layer a v x ∧ 0 < x 2 := by
  have hs := band_scale ht h
  rw [abs_of_pos hd] at hs
  obtain ⟨h₁,h₂⟩ := h
  unfold Low at h₁
  unfold High at h₂
  unfold layer
  exact ⟨not_lt.mpr (by linarith only [hs,h₂,hd,mul_le_mul_of_nonneg_right hu hd.le]),
    by linarith only [hs,h₁,hd,mul_le_mul_of_nonneg_right hv hd.le],
    by linarith only [hs,h₁,hd,mul_le_mul_of_nonneg_right ht.1 hd.le]⟩

theorem covered (ht : t ∈ slopeRange) (h : Low a t x)
    (hu : t + 1/1000 ≤ u) (hv : v + 1/1000 ≤ t) :
    layer a u x ∨ layer a v x := by
  rcases lt_or_ge (t*gap a x + scale a x) (x 2) with hi|hi
  · have hx := scale_nonneg a x
    unfold layer
    rcases le_total (gap a x) 0 with hh|hh
    · exact .inl (by linarith only [hi,hx,hh,mul_le_mul_of_nonpos_right hu hh])
    exact .inr (by linarith only [hi,hx,hh,mul_le_mul_of_nonneg_right hv hh])
  have hb : Band a t x := ⟨h,hi⟩
  rcases (band_gap ht hb).lt_or_gt with hd|hd
  · exact .inl (band_neg ht hb hd hu hv).1
  exact .inr (band_pos ht hb hd hu hv).2.1

theorem middle (ht : t ∈ slopeRange) (hl : Low a t x) (hu : High a u x)
    (hu' : u ∈ slopeRange) : |x 2| ≤ 4*|gap a x| := by
  have h₁ := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (gap a x))
  have h₂ := mul_le_mul_of_nonneg_right hu'.2 (abs_nonneg (gap a x))
  unfold Low scale size at hl
  unfold High scale size at hu
  rcases le_total 0 (x 2) with h|h
  · rw [abs_of_nonneg h] at hu ⊢
    linarith only [hu,h₂,mul_le_mul_of_nonneg_left (le_abs_self (gap a x))
      (zero_le_one.trans hu'.1),abs_nonneg (gap a x)]
  rw [abs_of_nonpos h] at hl ⊢
  linarith only [hl,h₁,mul_le_mul_of_nonneg_left (neg_le_abs (gap a x))
    (zero_le_one.trans ht.1),abs_nonneg (gap a x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
