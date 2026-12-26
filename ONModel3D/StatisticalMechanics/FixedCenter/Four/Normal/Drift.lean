module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Branch

/-! For an untilted edge the two weights implement shifts by ordinary
real planar vectors. In local coordinates a time increment v contributes
the drift v A conj C. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

theorem norm_shift (v : ℝ) (x u : ℂ) :
    ‖x - (v:ℂ)*u‖^2 = ‖x‖^2 + v^2*‖u‖^2 - 2*v*(x*conj u).re := by
  simp only [Complex.sq_norm, Complex.normSq_sub,
    Complex.normSq_ofReal, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem pdf_shift (hv : 0 < v) (a u z : ℂ) :
    pdf v (a + (v:ℂ)*u) z =
      pdf v a z * Real.exp (((z-a) * conj u).re - v * ‖u‖^2/2) := by
  rw [pdf, pdf, mul_assoc _ (Real.exp _), ← Real.exp_add, ← sub_sub, norm_shift]
  congr 2
  field_simp
  ring

theorem pdf_shift_complex (hv : 0 < v) (a u z : ℂ) :
    (pdf v (a + (v:ℂ)*u) z : ℂ) =
      (pdf v a z : ℂ) * Complex.exp (dot 0 (z-a) u - ((v * ‖u‖^2/2 : ℝ) : ℂ)) := by
  rw [pdf_shift hv, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub, dot_zero]

theorem pdf_step (hv : 0 < v) (A C Z W : ℂ) :
    (pdf v (Z + (v:ℂ)*A*conj C) W : ℂ) = (pdf v Z W : ℂ) * step v 0 A C (W-Z) := by
  rw [mul_assoc (v:ℂ), pdf_shift_complex hv, step, dot_mul, norm_mul, Complex.norm_conj]
  congr 4
  ring

theorem pdf_branch (hs : 0 < s) (A C Z : ℂ) :
    (pdf s (localMean s A C) Z : ℂ) = (pdf s 1 Z : ℂ) * branch s 0 A C Z :=
  pdf_step hs A C 1 Z

theorem pdf_center (hβ : 0 < β) (A D C : ℂ) :
    (pdf β ((β:ℂ)*(A+D)) C : ℂ) * Complex.exp ((β:ℂ) * dot 0 A D) =
      (pdf β 0 C : ℂ) * center β 0 A D C := by
  have he := pdf_shift_complex hβ 0 (A+D) C
  rw [zero_add, sub_zero] at he
  rw [he, mul_assoc, ← Complex.exp_add, center]
  simp only [dot_zero, Complex.sq_norm, Complex.normSq_add, map_add, mul_add, Complex.add_re]
  push_cast
  congr 2
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
