module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Joint
public import UniqueCFT.Conformal.Modular.Bisognano.Cone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordered rapidity windows. Both imaginary null coordinates have the
same upper and lower bounds after the common sine parameter is removed.
Strict separation gives a point of the forward tube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open QFTInfra.Foundation OSReconstruction
open scoped Real

def narrow (x : Point 2) : Prop := 0 < x 0 ∧ x 0 < π/2

def low (x : Point 2) : ℝ := Real.exp (x 1 - x 0) * (2 / π * x 0)
def high (x : Point 2) : ℝ := Real.exp (x 1 + x 0) * x 0

structure Ordered {n : ℕ} (x : Config 2 n) : Prop where
  small : ∀ i, narrow (x i)
  apart : ∀ i j, i < j → high (x i) < low (x j)

def band : Set ℂ := {z | z.re ≤ 0 ∧ 0 ≤ z.im ∧ z.im ≤ π}

theorem band_bound {z : ℂ} (hz : z ∈ band) :
    |(exp z).re| ≤ 1 ∧ (exp z).im ∈ Icc (0:ℝ) 1 := by
  have he : ‖exp z‖ ≤ 1 := by rw [norm_exp,Real.exp_le_one_iff]; exact hz.1
  refine ⟨(abs_re_le_norm _).trans he,?_,(le_abs_self _).trans ((abs_im_le_norm _).trans he)⟩
  rw [exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2)

def imaginary (z : ℂ) (x : Point 2) : Point 2 := fun i => (point z x i).im

theorem imaginary_add (z : ℂ) (x : Point 2) :
    imaginary z x 0 + imaginary z x 1 =
      Real.exp (x 1 + (exp z).re * x 0) * Real.sin ((exp z).im * x 0) := by
  change (exp (x 1) * sinh (exp z * x 0)).im + (exp (x 1) * cosh (exp z * x 0)).im = _
  rw [← add_im,← mul_add,add_comm (sinh _),cosh_add_sinh,← exp_add,exp_im]
  simp

theorem imaginary_sub (z : ℂ) (x : Point 2) :
    imaginary z x 0 - imaginary z x 1 =
      Real.exp (x 1 - (exp z).re * x 0) * Real.sin ((exp z).im * x 0) := by
  change (exp (x 1) * sinh (exp z * x 0)).im - (exp (x 1) * cosh (exp z * x 0)).im = _
  rw [← sub_im,← mul_sub,← neg_sub (cosh _),cosh_sub_sinh,mul_neg,← exp_add,neg_im,exp_im]
  simp [sub_eq_add_neg]

theorem imaginary_two (z : ℂ) (x : Point 2) : imaginary z x 2 = 0 := rfl

variable {z : ℂ} {x y : Point 2}

private theorem span_bound (hz : z ∈ band) (hx : narrow x) {a : ℝ} (ha : |a| ≤ 1) :
    Real.exp (x 1 + a * x 0) * Real.sin ((exp z).im * x 0) ∈
      Icc (low x * (exp z).im) (high x * (exp z).im) := by
  have hi := (band_bound hz).2
  have h₁ := mul_nonneg hi.1 hx.1.le
  have h₂ := (mul_le_of_le_one_left hx.1.le hi.2).trans hx.2.le
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hx.1.le
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hx.1.le
  have hl : 0 ≤ 2 / π * ((exp z).im * x 0) :=
    mul_nonneg (by positivity) h₁
  constructor
  · rw [low,mul_assoc,mul_assoc,mul_comm (x 0)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [h₃]))
      (Real.mul_le_sin h₁ h₂) hl (Real.exp_pos _).le
  · rw [high,mul_assoc,mul_comm (x 0)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [h₄])) (Real.sin_le h₁)
      (hl.trans (Real.mul_le_sin h₁ h₂)) (Real.exp_pos _).le

theorem plus_bound (hz : z ∈ band) (hx : narrow x) :
    imaginary z x 0 + imaginary z x 1 ∈ Icc (low x * (exp z).im) (high x * (exp z).im) := by
  rw [imaginary_add]
  exact span_bound hz hx (band_bound hz).1

theorem minus_bound (hz : z ∈ band) (hx : narrow x) :
    imaginary z x 0 - imaginary z x 1 ∈ Icc (low x * (exp z).im) (high x * (exp z).im) := by
  rw [imaginary_sub,sub_eq_add_neg,← neg_mul]
  exact span_bound hz hx (by rw [abs_neg]; exact (band_bound hz).1)

theorem low_pos (hx : narrow x) : 0 < low x :=
  mul_pos (Real.exp_pos _) (mul_pos (by positivity) hx.1)

theorem imaginary_zero (hz : z ∈ band) (hx : narrow x) (he : (exp z).im = 0) :
    imaginary z x = 0 := by
  have hp := plus_bound hz hx
  have hm := minus_bound hz hx
  rw [he,mul_zero,mul_zero,Icc_self,mem_singleton_iff] at hp hm
  funext j
  fin_cases j
  · exact show imaginary z x 0 = 0 by linarith only [hp,hm]
  · exact show imaginary z x 1 = 0 by linarith only [hp,hm]
  · exact imaginary_two z x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
