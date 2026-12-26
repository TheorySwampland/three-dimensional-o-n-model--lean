module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Center

/-! Removing a terminal observation of a branch leaves the factor at
the previous time unchanged. The local increment is standard and the
factor C supplies the scaling d(R) = R². See response/trace.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

def step (v a : ℝ) (A C W : ℂ) :=
  Complex.exp (dot a (C*W) A - ((v * ‖C‖^2 * ‖A‖^2/2 : ℝ) : ℂ))

theorem step_eq (v a : ℝ) (A C W : ℂ) :
    step v a A C W =
      Complex.exp (forward a (A*conj C) * W + backward a (A*conj C) * conj W) /
        Complex.exp ((v * ‖C‖^2 * ‖A‖^2/2 : ℝ) : ℂ) := by
  rw [step, dot_mul, linear, Complex.exp_sub]

theorem step_exponent (v a : ℝ) (A C : ℂ) :
    2 * (v:ℂ) * forward a (A*conj C) * backward a (A*conj C) =
      ((v * ‖C‖^2 * ‖A‖^2/2 : ℝ) : ℂ) := by
  have h := diagonal a (A*conj C)
  rw [norm_mul, Complex.norm_conj] at h
  push_cast at h ⊢
  linear_combination (v:ℂ)/2 * h

theorem integrable_step (v a : ℝ) (A C : ℂ) :
    Integrable (step v a A C) (gauss v 0) := by
  rw [show step v a A C = _ from funext (step_eq v a A C)]
  exact (integrable_mgf v _ _).div_const _

theorem integral_step (hv : 0 ≤ v) (a : ℝ) (A C : ℂ) :
    (∫ W, step v a A C W ∂gauss v 0) = 1 := by
  simp only [step_eq]
  rw [integral_div, integral_mgf hv, step_exponent, div_self (Complex.exp_ne_zero _)]

theorem branch_add (s v a : ℝ) (A C Z W : ℂ) :
    branch (s+v) a A C (Z+W) = branch s a A C Z * step v a A C W := by
  rw [branch, branch, step, ← Complex.exp_add, add_sub_right_comm, mul_add, dot_add]
  congr 1
  push_cast
  ring

theorem integrable_increment (s v a : ℝ) (A C Z : ℂ) :
    Integrable (branch (s+v) a A C) (gauss v Z) := by
  rw [← integrable_shift v Z]
  simp only [branch_add]
  exact (integrable_step v a A C).const_mul _

theorem integral_increment (s : ℝ) (hv : 0 ≤ v) (a : ℝ) (A C Z : ℂ) :
    (∫ W, branch (s+v) a A C W ∂gauss v Z) = branch s a A C Z := by
  rw [← integral_shift v Z]
  simp only [branch_add, integral_const_mul, integral_step hv, mul_one]

theorem integrable_branch (s a : ℝ) (A C : ℂ) :
    Integrable (branch s a A C) (gauss s 1) := by
  simpa only [zero_add] using integrable_increment 0 s a A C 1

theorem integral_branch (hs : 0 ≤ s) (a : ℝ) (A C : ℂ) :
    (∫ Z, branch s a A C Z ∂gauss s 1) = 1 := by
  have h0 : branch 0 a A C 1 = 1 := by simp [branch, dot]
  simpa only [zero_add, h0] using integral_increment 0 hs a A C 1

theorem branch_left (s a : ℝ) (A C Z : ℂ) :
    branch s (-a) A C Z =
      Complex.exp (dot a A (C * (Z - 1)) - ((s * ‖C‖^2 * ‖A‖^2/2 : ℝ) : ℂ)) := by
  rw [branch, dot_neg]

theorem integral_branch_left (hs : 0 ≤ s) (a : ℝ) (A C : ℂ) :
    (∫ Z, branch s (-a) A C Z ∂gauss s 1) = 1 := integral_branch hs _ _ _

theorem combine_left (β s a : ℝ) (A D C Z W : ℂ) :
    center β (-a) D A C * branch s (-a) A C Z * branch s 0 D C W =
      Complex.exp (dot a A (C*Z) + dot 0 (C*W) D -
        (((β + s * ‖C‖^2) * (‖A‖^2 + ‖D‖^2) / 2 : ℝ) : ℂ)) := by
  rw [center, branch, branch, ← Complex.exp_add, ← Complex.exp_add,
    mul_sub, mul_one, mul_sub, mul_one, dot_sub, dot_sub, dot_neg, dot_neg]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
