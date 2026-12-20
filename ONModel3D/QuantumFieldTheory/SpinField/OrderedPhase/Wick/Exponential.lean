module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Opposite real exponentials in two compactly supported slots.
Only the product of an exponential with its test is made a Schwartz
function. The shifted Laplacian leaves a quadratic polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest)

def expTest (i : Fin 3) (t : ℝ) (f : RealTest) (hf : HasCompactSupport (⇑f)) : RealTest :=
  HasCompactSupport.toSchwartzMap (f := (fun x : Point 2 => Real.exp (t * x i)) * ⇑f)
    hf.mul_left (ContDiff.mul (by fun_prop) (f.smooth _))

@[simp] theorem expTest_apply (i : Fin 3) (t : ℝ) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (x : Point 2) :
    expTest i t f hf x = Real.exp (t * x i) * f x := rfl

theorem tsupport_expTest (i : Fin 3) (t : ℝ) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    tsupport (⇑(expTest i t f hf)) = tsupport (⇑f) := by
  unfold tsupport
  congr 1
  ext x
  simp [Function.mem_support,Real.exp_ne_zero]

theorem hasCompactSupport_expTest (i : Fin 3) (t : ℝ) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) : HasCompactSupport (⇑(expTest i t f hf)) := by
  change IsCompact (tsupport _)
  rw [tsupport_expTest]
  exact hf

private theorem derivative_exp_mul (i j : Fin 3) (t : ℝ) (f : RealTest) (x : Point 2) :
    fderiv ℝ (fun y => Real.exp (t * y i) * f y) x (Pi.single j 1) =
      Real.exp (t * x i) * (axisDerivative j f x + (if j = i then t else 0) * f x) := by
  have h : DifferentiableAt ℝ (fun y : Point 2 => t * y i) x := by fun_prop
  have he : fderiv ℝ (fun y : Point 2 => y i) x = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj i : Point 2 →L[ℝ] ℝ).fderiv
  rw [fderiv_fun_mul h.exp f.differentiableAt,fderiv_exp h,
    fderiv_const_mul (a := fun y : Point 2 => y i) (by fun_prop),he]
  change Real.exp (t * x i) * axisDerivative j f x +
    f x * (Real.exp (t * x i) * (t * (Pi.single j 1 : Point 2) i)) = _
  by_cases hij : j = i <;> simp [hij,Ne.symm]
  ring

theorem axisDerivative_expTest (i j : Fin 3) (t : ℝ) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (x : Point 2) :
    axisDerivative j (expTest i t f hf) x =
      Real.exp (t * x i) * (axisDerivative j f x + (if j = i then t else 0) * f x) :=
  derivative_exp_mul i j t f x

private theorem second_expTest (i j : Fin 3) (t : ℝ) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (x : Point 2) :
    axisDerivative j (axisDerivative j (expTest i t f hf)) x =
      Real.exp (t * x i) * (axisDerivative j (axisDerivative j f) x +
        if j = i then 2*t*axisDerivative i f x + t^2*f x else 0) := by
  let g := axisDerivative j f + (if j = i then t else 0) • f
  have he : ⇑(axisDerivative j (expTest i t f hf)) =
      fun y => Real.exp (t * y i) * g y := funext (axisDerivative_expTest i j t f hf)
  change fderiv ℝ (⇑(axisDerivative j (expTest i t f hf))) x (Pi.single j 1) = _
  rw [he,derivative_exp_mul]
  by_cases hij : j = i <;> simp [g,hij,smul_eq_mul]
  ring

theorem negativeLaplace_expTest (i : Fin 3) (t : ℝ) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (x : Point 2) :
    negativeLaplace (expTest i t f hf) x = Real.exp (t * x i) *
      (negativeLaplace f x - 2*t*axisDerivative i f x - t^2*f x) := by
  have h (g : RealTest) : negativeLaplace g x = -∑ j, axisDerivative j (axisDerivative j g) x :=
    negativeLaplace_apply g x
  rw [h,h f]
  simp only [second_expTest,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

theorem testMul_expTest_negativeLaplace (i : Fin 3) (t : ℝ) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    testMul (expTest i (-t) f hf) (negativeLaplace (expTest i t g hg)) =
      testMul f (negativeLaplace g) - (2*t) • testMul f (axisDerivative i g) -
        (t^2) • testMul f g := by
  apply SchwartzMap.ext
  intro x
  simp only [testMul_apply,expTest_apply,negativeLaplace_expTest,sub_apply,smul_apply,
    smul_eq_mul,neg_mul]
  rw [mul_mul_mul_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
