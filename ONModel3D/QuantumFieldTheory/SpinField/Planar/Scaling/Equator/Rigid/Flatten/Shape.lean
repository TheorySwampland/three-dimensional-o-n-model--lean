module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Flatten.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Flatten.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Coordinate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The geometric frequency on the strip edges. The positive
denominator on the real diameter makes the center removable even
when the unsimplified coordinate has a pole there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Set Real
open scoped ContDiff

def chord (c u : ℝ) := (1-u)^2 + 4*c*u

def bottom (c u : ℝ) := 2 * (log (1-u^2) - log (chord c u))

variable {c u : ℝ}

theorem chord_pos (hc : c ∈ Ioo (0 : ℝ) 1) (u : ℝ) : 0 < chord c u := by
  unfold chord
  rcases lt_trichotomy u 0 with h | h | h
  · rw [show (1-u)^2 + 4*c*u = (1+u)^2 + 4 * (1-c) * (-u) by ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hc.2)) (neg_pos.mpr h))
  · simp [h]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by norm_num) hc.1) h)

theorem diameter_pos (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  rw [← sq_abs]
  exact sub_pos.mpr (pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr hu) (by decide))

@[simp] theorem bottom_zero (c : ℝ) : bottom c 0 = 0 := by simp [bottom, chord]

theorem bottom_smooth (hc : c ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (bottom c) u := by
  have hp := (diameter_pos hu).ne'
  have hq := (chord_pos hc u).ne'
  unfold bottom
  have h : ContDiff ℝ ∞ (chord c) := by unfold chord; fun_prop
  fun_prop (disch := assumption)

theorem bottom_flat (hc : c ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) (hn : u ≠ 0) :
    bottom c u = vertex c (flat u) := by
  have hm := (sub_pos.mpr hu.2).ne'
  have hp : 1+u ≠ 0 := by linarith only [hu.1]
  have h₄ : 4*u ≠ 0 := mul_ne_zero (by norm_num) hn
  rw [vertex_split, show flat u + 1 = (1+u)^2/(4*u) by unfold flat; field_simp; ring,
    show flat u + c = chord c u/(4*u) by unfold flat chord; field_simp, flat,
    log_div (pow_ne_zero 2 hp) h₄, log_div (pow_ne_zero 2 hm) h₄, log_div (chord_pos hc u).ne' h₄,
    log_pow, log_pow, bottom, show 1-u^2 = (1+u)*(1-u) by ring, log_mul hp hm]
  push_cast
  ring

theorem base_interior (t : ℝ) : base t ∈ Ioo (-1 : ℝ) 1 := by
  unfold base
  have hp := Real.exp_pos (t/2)
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem bottom_value (hc : c ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    bottom c (base t) = log (exp t / (1-c+c*exp t)^2) := by
  have hd := (diameter_pos (base_interior t)).ne'
  have hh := (chord_pos hc (base t)).ne'
  have he : exp t = (exp (t/2))^2 := by rw [sq, ← Real.exp_add, add_halves]
  rw [bottom, ← log_div hd hh, ← Nat.cast_two, ← log_pow]
  congr 1
  have hv : 1-c+c*exp t ≠ 0 := (add_pos (sub_pos.mpr hc.2) (mul_pos hc.1 (Real.exp_pos t))).ne'
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ hh) (pow_ne_zero _ hv), he]
  unfold chord base
  field_simp
  ring

theorem top_value (c t : ℝ) (hn : c ≠ ratio t) :
    top c (ratio t) = log (exp t / (1-c-c*exp t)^2) := by
  rw [top_log (ratio_mem _) hn]
  congr 1
  have he : 1-c-c*exp t = -(c - ratio t) * (1+exp t) := by unfold ratio; field_simp; ring
  have h₁ := sub_ne_zero.mpr hn
  have h₂ : 1-c-c*exp t ≠ 0 := he.symm ▸ mul_ne_zero (neg_ne_zero.mpr h₁) (by positivity)
  rw [div_eq_div_iff (pow_ne_zero _ h₁) (pow_ne_zero _ h₂), he]
  unfold ratio
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
