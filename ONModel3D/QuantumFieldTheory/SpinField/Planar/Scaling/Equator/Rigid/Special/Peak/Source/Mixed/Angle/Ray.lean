module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The coordinate and diagonal reflection inequalities give
opposite sign tests for the potential double pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {r : ℝ}

def height (r : ℝ) := (1-r)/(1+r)

theorem height_lt (hr : 0 < r) : |height r| < 1 := by
  rw [height,abs_lt,lt_div_iff₀ (by linarith : 0 < 1+r),div_lt_iff₀ (by linarith : 0 < 1+r)]
  constructor <;> linarith

theorem height_swap (hr : 0 < r) :
    height (height r) = r ∧ height (-height r) = r⁻¹ := by
  have hu := abs_lt.mp (height_lt hr)
  have h₁ : 1 + height r ≠ 0 := by linarith [hu.1]
  have h₂ : 1 + -height r ≠ 0 := by linarith [hu.2]
  have h₃ : 1+r ≠ 0 := by linarith
  constructor
  · rw [height,div_eq_iff h₁,height]
    field_simp
    ring
  · rw [height,div_eq_iff h₂,height]
    field_simp
    ring

theorem Slice.real_ray (h : Slice f) (ha : LocalPositive (fun x => f x)) (hr : 0 < r) :
    0 ≤ (angular f r).re ∧ (angular f r).im = 0 := by
  rw [on_right f (by simpa using hr.le : 0 ≤ (r:ℂ).re),right]
  have ht := h.axis ha (height_lt hr)
  simpa only [height,ratio,ofReal_div,ofReal_sub,ofReal_one,ofReal_add] using ht

theorem Slice.imaginary_ray (h : Slice f) (ha : LocalPositive (diagonal f)) (hr : 0 < r) :
    0 ≤ (angular f (I*r)).re := by
  have he := h.invert (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hr.ne'))
  rw [mul_inv,inv_I,neg_mul,h.flip] at he
  obtain ⟨h₁,h₂⟩ := height_swap hr
  have h₃ : parameter (I*↑(height r)) = (r:ℂ) :=
    (parameter_I _).trans (congrArg Complex.ofReal h₁)
  have h₄ : parameter (-(I*↑(height r))) = (r:ℂ)⁻¹ := by
    rw [← mul_neg,← ofReal_neg,parameter_I]
    exact (congrArg Complex.ofReal h₂).trans (ofReal_inv _)
  have ht := (ha.congr h.tilt_germ).diameter h.tilt_analytic (height_lt hr)
  rw [tilt,tilt,h₃,h₄,he,neg_sq,weight,← ofReal_pow,add_re,div_ofReal_re] at ht
  have hp : 0 < (1-height r^2)^3 := pow_pos (weight_pos (height_lt hr)) _
  have h₀ : 0 ≤ (angular f (I*r)).re / (1-height r^2)^3 := by linarith only [ht]
  simpa only [div_mul_cancel₀ _ hp.ne'] using mul_nonneg h₀ hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
