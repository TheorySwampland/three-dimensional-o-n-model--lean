module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Wave
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Translate
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The transform of the derivatives of a smooth test. A coordinate derivative is
multiplication by the momentum, and the divergence is its inner product with the
transforms of the components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.OrderedPhase.Spectral
open QuantumFieldTheory.SpinField.Critical

/-- A derivative multiplies the transform by the momentum. -/
theorem windowTransform_axisDerivative (i : Fin 3) (f : RealTest) (q : Point 2) :
    windowTransform (axisDerivative i f) q = -(Complex.I * q i) * windowTransform f q := by
  let e : Point 2 := Pi.single i 1
  have h1 (x : Point 2) : HasFDerivAt (fun x : Point 2 => ∑ j, q j * x j)
      (∑ j, q j • (ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).const_mul (q j)
  have hw (x : Point 2) := (((Complex.ofRealCLM.hasFDerivAt.comp x (h1 x)).mul_const Complex.I).cexp)
  have hc (x : Point 2) : DifferentiableAt ℝ (planeWave q) x := (hw x).differentiableAt
  have hd (x : Point 2) : fderiv ℝ (planeWave q) x e = Complex.I * q i * planeWave q x := by
    refine (congrArg (fun L => L e) (hw x).fderiv).trans ?_
    simp [e, Pi.single_apply, planeWave]
    ring
  have hi (g : RealTest) : Integrable fun x => g x • planeWave q x := by
    refine (g.integrable (μ := volume)).norm.mono'
      ((g.continuous.smul (continuous_planeWave q)).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul, norm_planeWave, mul_one]
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure (Point 2)))
    (f := ⇑f) (g := planeWave q) (v := e) (hi (axisDerivative i f)) (by
      simp only [hd]
      refine ((hi f).const_mul (Complex.I * q i)).congr (.of_forall fun x => ?_)
      simp only [Complex.real_smul]
      ring) (hi f) (fun x _ => f.differentiableAt) (fun x _ => hc x)
  have h2 : windowTransform (axisDerivative i f) q = ∫ x, fderiv ℝ f x e • planeWave q x := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (mul_comm _ _).trans (Complex.real_smul).symm
  rw [h2, ← neg_eq_iff_eq_neg.mpr h, windowTransform, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hd, Complex.real_smul]
  ring

theorem windowTransform_sum {ι : Type} (s : Finset ι) (f : ι → RealTest) (q : Point 2) :
    windowTransform (∑ i ∈ s, f i) q = ∑ i ∈ s, windowTransform (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [windowTransform]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, windowTransform_add, ih]

theorem windowTransform_div (u : Fin 3 → RealTest) (q : Point 2) :
    windowTransform (div u) q = -Complex.I * ∑ i, (q i : ℂ) * windowTransform (u i) q := by
  rw [div, windowTransform_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [windowTransform_axisDerivative]
  ring

theorem windowTransform_div_grad (f : RealTest) (q : Point 2) :
    windowTransform (div (grad f)) q = -((∑ i, (q i)^2 : ℝ) : ℂ) * windowTransform f q := by
  rw [windowTransform_div]
  simp only [grad, windowTransform_axisDerivative]
  push_cast
  rw [Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (q i : ℂ)^2 * windowTransform f q * Complex.I_sq

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
