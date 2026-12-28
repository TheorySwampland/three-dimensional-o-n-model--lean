module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Face
import Mathlib.Tactic.Ring

/-! Each lattice box average buys one further physical difference.
The original linear cutoff only needs a first difference bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Equator.Trace.Source.Local (blur blur_step)
open Stress.Fixed.Construction.Displacement (origin_mem)
open Ward.Cubic (increment Regular)
open Ward.Blur (triple blur_le)

variable {a : Spacing} {f : Site → ℝ} {B : ℝ} {v : Site} {n : ℕ}

theorem commute_increment (a : Spacing) (v w : Site) (f : Site → ℝ) :
    increment a v (increment a w f) = increment a w (increment a v f) := by
  funext y
  simp only [increment,add_right_comm y v w]
  ring

theorem blur_increment (r : ℕ) (a : Spacing) (v : Site) (f : Site → ℝ) :
    increment a v (blur r f) = blur r (increment a v f) := by
  funext y
  simp only [increment,blur,← Finset.mul_sum,Finset.sum_sub_distrib,mul_sub,
    add_right_comm y v]
  ring

theorem blur_step_bound (r : ℕ) (a : Spacing) (hf : ∀ y, |f y| ≤ B)
    (hv : v ∈ box 1) (y : Site) :
    |increment a v (blur r f) y| ≤ B * (12 / (a.val * (2*(r:ℝ)+1))) := by
  have hs := blur_step r hv (origin_mem 1) hf y
  rw [add_zero] at hs
  rw [increment,abs_mul,abs_of_pos (inv_pos.mpr a.property)]
  refine (mul_le_mul_of_nonneg_left hs (inv_pos.mpr a.property).le).trans_eq ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem blur_derivatives (r : ℕ) (hf : Regular a B n f) (hv : v ∈ box 1) :
    Regular a (B * (12 / (a.val*(2*(r:ℝ)+1)))) n (increment a v (blur r f)) := by
  induction n generalizing f with
  | zero => exact blur_step_bound r a hf.bound hv
  | succ n ih =>
    refine ⟨blur_step_bound r a hf.bound hv,fun w hw => ?_⟩
    rw [commute_increment a w v,blur_increment r a w]
    exact ih (hf.move hw)

theorem blur_regular (r : ℕ) (hf : Regular a B n f) :
    Regular a (B * (1 + 12 / (a.val*(2*(r:ℝ)+1)))) (n+1) (blur r f) := by
  have ha : 0 < a.val := a.property
  have hb := hf.nonneg
  refine ⟨fun y => ?_,fun v hv => (blur_derivatives r hf hv).mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)⟩
  have h : |(0:ℝ) - blur r f y| ≤ B := blur_le fun z _ => by simpa using hf.bound (y+z)
  rw [zero_sub,abs_neg] at h
  exact h.trans (le_mul_of_one_le_right hb (le_add_of_nonneg_right (by positivity)))

theorem regular (r : ℕ) (hf : ∀ y, |f y| ≤ B)
    (hv : ∀ y v, v ∈ box 1 → |f (y+v) - f y| ≤ B*a.val) :
    Regular a (B * (1 + 12 / (a.val*(2*(r:ℝ)+1)))^3) 4 (triple r f) := by
  have h : Regular a B 1 f := by
    refine ⟨hf,fun v h y => ?_⟩
    rw [increment,abs_mul,abs_of_pos (inv_pos.mpr a.property),
      inv_mul_eq_div,div_le_iff₀ a.property]
    exact hv y v h
  rw [triple,pow_succ,pow_two,← mul_assoc,← mul_assoc]
  exact blur_regular r (blur_regular r (blur_regular r h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
