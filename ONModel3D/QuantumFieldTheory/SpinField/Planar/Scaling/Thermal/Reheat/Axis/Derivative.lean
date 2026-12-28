module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Reading
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform bounds on the first two derivatives of a heated
logarithmic spectral density. The gain cancels between numerator
and denominator before compactness is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (axialSpectrum square Decays SmoothWindow quotient)
open scoped Topology ContDiff

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {w v : ℝ → ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hw : SmoothWindow w)

include hS hg hη hc hC hw

theorem ratio_bound (hv : Decays v) :
    ∃ A ≥ (0:ℝ), ∀ P ∈ family S, ∀ s, |quotient w v P s| ≤ A := by
  have hh : ContinuousOn (fun P => quotient w v P 0) (family S) :=
    (initial hS hg hη hc hC hv).div (initial hS hg hη hc hC hw.test)
      (fun _ hP => ((spectrum hS hg hη hc hC hw hP).square_pos 0).ne')
  obtain ⟨B,hB⟩ := (hg.compact_family hη hc hS).bddAbove_image hh.abs
  refine ⟨|B|,abs_nonneg _,fun P hP s => ?_⟩
  have he : quotient w v P s = quotient w v (action s P) 0 := by
    have h₁ := square_action hS hg hη hc hC hP hv.continuous s 0
    have h₂ := square_action hS hg hη hc hC hP hw.test.continuous s 0
    rw [zero_add] at h₁ h₂
    rw [quotient,h₁,h₂,mul_div_mul_left _ _ (positive hS hg hη hc hC hP s).ne']
    rfl
  rw [he]
  exact (hB (mem_image_of_mem _ (hg.action_mem hη hc hC hS hP s))).trans (le_abs_self _)

theorem derivative (hP : P ∈ family S) (s : ℝ) :
    HasDerivAt (logDensity w P) (3 + quotient w (deriv w) P s) s := by
  have hs := spectrum hS hg hη hc hC hw hP
  have hd := differentiate hS hg hη hc hC hw.test hP (hw.smooth.differentiable (by simp)) hw.first s
  simpa only [mul_one,quotient] using!
    (((hasDerivAt_id' s).const_mul 3).add (hd.log (hs.square_pos s).ne'))

theorem curvature (hP : P ∈ family S) (s : ℝ) :
    HasDerivAt (deriv (logDensity w P))
      (quotient w (deriv (deriv w)) P s - quotient w (deriv w) P s ^ 2) s := by
  have hn := ((spectrum hS hg hη hc hC hw hP).square_pos s).ne'
  have hd := differentiate hS hg hη hc hC hw.test hP (hw.smooth.differentiable (by simp)) hw.first s
  have hv : Differentiable ℝ (deriv w) :=
    (hw.smooth.of_le (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv'.differentiable one_ne_zero
  have he := differentiate hS hg hη hc hC hw.first hP hv hw.second s
  rw [show deriv (logDensity w P) = fun t => 3 + quotient w (deriv w) P t from
    funext fun t => (derivative hS hg hη hc hC hw hP t).deriv]
  convert! (he.div hd hn).const_add 3 using 1
  unfold quotient
  field_simp

theorem regularity :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ P ∈ family S,
      (∀ t, |deriv (logDensity w P) t| ≤ A) ∧
      ∀ x v, |deriv (logDensity w P) (x+v) - deriv (logDensity w P) x| ≤ B * |v| := by
  obtain ⟨A,ha,hA⟩ := ratio_bound hS hg hη hc hC hw hw.first
  obtain ⟨B,hb,hB⟩ := ratio_bound hS hg hη hc hC hw hw.second
  refine ⟨3+A,B+A^2,by positivity,by positivity,fun P hP => ⟨fun t => ?_,fun x v => ?_⟩⟩
  · rw [(derivative hS hg hη hc hC hw hP t).deriv]
    exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_pos (by norm_num))) (hA P hP t))
  have he := curvature hS hg hη hc hC hw hP
  have hu (t) : ‖quotient w (deriv (deriv w)) P t - quotient w (deriv w) P t ^ 2‖ ≤ B + A ^ 2 := by
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add (hB P hP t) ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA P hP t) _
  simpa only [Real.norm_eq_abs,add_sub_cancel_left] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (he t).hasDerivWithinAt) (fun t _ => hu t) (mem_univ x) (mem_univ (x+v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
