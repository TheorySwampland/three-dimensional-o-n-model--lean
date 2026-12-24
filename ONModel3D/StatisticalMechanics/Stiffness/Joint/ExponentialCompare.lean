module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.JointExponential
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Bound

/-! Two observables with bounded exponential moments and a small mean square
difference have nearly equal exponential means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem abs_exp_sub_le (x z : ℝ) :
    |Real.exp x - Real.exp z| ≤ |x - z| * (Real.exp x + Real.exp z) := by
  have h (x z : ℝ) (hxz : z ≤ x) : Real.exp x - Real.exp z ≤ (x - z) * Real.exp x := by
    have h1 := Real.add_one_le_exp (z - x)
    have h2 : Real.exp z = Real.exp (z - x) * Real.exp x := by
      rw [← Real.exp_add, sub_add_cancel]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
    rw [← h2] at h3
    linarith only [h3]
  rcases le_total z x with hxz | hxz
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxz)), abs_of_nonneg (sub_nonneg.mpr hxz)]
    nlinarith only [h x z hxz, mul_nonneg (sub_nonneg.mpr hxz) (Real.exp_nonneg z)]
  · rw [abs_sub_comm, abs_sub_comm x z, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxz)),
      abs_of_nonneg (sub_nonneg.mpr hxz)]
    nlinarith only [h z x hxz, mul_nonneg (sub_nonneg.mpr hxz) (Real.exp_nonneg x)]

/-- Exponential means of two observables with a small mean square difference. -/
theorem abs_integral_exp_sub_le {X Y : SpinConfiguration N → ℝ} (hX : Continuous X)
    (hY : Continuous Y) {t d A B : ℝ} (hd : ∫ σ, (X σ - Y σ)^2 ∂ν.toMeasure ≤ d)
    (hA : ∫ σ, Real.exp (2 * t * X σ) ∂ν.toMeasure ≤ A)
    (hB : ∫ σ, Real.exp (2 * t * Y σ) ∂ν.toMeasure ≤ B) :
    |(∫ σ, Real.exp (t * X σ) ∂ν.toMeasure) - ∫ σ, Real.exp (t * Y σ) ∂ν.toMeasure| ≤
      |t| * (Real.sqrt d * Real.sqrt (2 * (A + B))) := by
  have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    integrable_continuous hF
  let E (σ : SpinConfiguration N) := Real.exp (t * X σ) + Real.exp (t * Y σ)
  have hE : Continuous E := by fun_prop
  have h1 : ∫ σ, E σ ^ 2 ∂ν.toMeasure ≤ 2 * (A + B) := by
    refine (integral_mono (hi (by fun_prop)) (hi (by fun_prop :
      Continuous fun σ => 2 * (Real.exp (2 * t * X σ) + Real.exp (2 * t * Y σ)))) fun σ => ?_).trans ?_
    · have h2 (x : ℝ) : Real.exp (2 * t * x) = Real.exp (t * x) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      simp only [E, h2]
      nlinarith only [sq_nonneg (Real.exp (t * X σ) - Real.exp (t * Y σ))]
    · rw [integral_const_mul, integral_add (hi (by fun_prop)) (hi (by fun_prop))]
      linarith only [hA, hB]
  rw [← integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
  refine abs_integral_le_integral_abs.trans ?_
  have h3 : (∫ σ, |Real.exp (t * X σ) - Real.exp (t * Y σ)| ∂ν.toMeasure) ≤
      |t| * ∫ σ, |X σ - Y σ| * E σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun σ => ?_
    refine (abs_exp_sub_le _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, mul_assoc]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))
  refine (le_abs_self _).trans ((Twist.abs_integral_mul_le (by fun_prop) hE).trans ?_)
  simp only [sq_abs]
  exact mul_le_mul (Real.sqrt_le_sqrt hd) (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
