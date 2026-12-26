module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Parity
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Fourier modes on the unit circle and two real exponentials.
Scaling the circle to unit length leaves its period in the mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green

open MeasureTheory Real
open Complex (I)

variable {s x ω : ℝ} {r R M : ℕ}

def decay (r : ℕ) (ω : ℝ) := Real.exp (-((r:ℝ)*ω/2))

theorem fourier_re (j : ℤ) (x : ℝ) :
    (fourier j (x : AddCircle (1:ℝ))).re = Real.cos (2*π*j*x) := by
  rw [fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

def profile (s x : ℝ) : ℂ :=
  Complex.exp (-(s:ℂ)*x) + Complex.exp (-(s:ℂ)) * Complex.exp ((s:ℂ)*x)

theorem profile_end (s : ℝ) : profile s 0 = profile s 1 := by
  simp only [profile, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, Complex.exp_zero]
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, add_comm]

theorem profile_re (s x : ℝ) :
    (profile s x).re = Real.exp (-s*x) + Real.exp (-s*(1-x)) := by
  have he : profile s x = ((Real.exp (-s*x) + Real.exp (-s*(1-x)) : ℝ) : ℂ) := by
    unfold profile
    push_cast
    rw [← Complex.exp_add]
    congr 2
    ring
  rw [he, Complex.ofReal_re]

def periodic (s : ℝ) : C(AddCircle (1:ℝ), ℂ) :=
  ⟨AddCircle.liftIco 1 0 (profile s), AddCircle.liftIco_zero_continuous
    (profile_end s) (by unfold profile; fun_prop)⟩

theorem periodic_apply (s : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    periodic s (x : AddCircle (1:ℝ)) = profile s x :=
  AddCircle.liftIco_coe_apply (p := (1:ℝ)) (a := 0) (f := profile s) (x := x) (by simpa only [zero_add] using hx)

def rate (s : ℝ) (j : ℤ) := (s:ℂ) - (2*π*j:ℝ) * I

theorem rate_ne (hs : s ≠ 0) (j : ℤ) : rate s j ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [rate, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, sub_zero, Complex.zero_re] at he
  exact hs he

theorem rate_exp (s : ℝ) (j : ℤ) : Complex.exp (rate s j) = Complex.exp s := by
  have he : rate s j = (s:ℂ) + (-j:ℤ) * (2 * π * I) := by
    unfold rate
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem rate_integral (hs : s ≠ 0) (j : ℤ) :
    (∫ x : ℝ in (0:ℝ)..1, Complex.exp (rate s j * x)) =
      (Complex.exp s - 1) / rate s j := by
  rw [integral_exp_mul_complex (rate_ne hs j), Complex.ofReal_zero, Complex.ofReal_one,
    mul_zero, mul_one, Complex.exp_zero, rate_exp]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Green
end
