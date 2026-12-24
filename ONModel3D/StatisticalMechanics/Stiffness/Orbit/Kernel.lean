module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Below
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPointPair
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! The Newton potential of a compact test is smooth. The Newton pairing with a
second test is the integral against the potential, and derivatives and reflections
act on the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair integral_newton_pair)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped ContDiff Convolution

/-- The Newton kernel. -/
def kernel (x : Point 2) : ℝ := (4 * Real.pi * Real.sqrt (∑ i, x i ^ 2))⁻¹

theorem kernel_nonneg (x : Point 2) : 0 ≤ kernel x := by unfold kernel; positivity

theorem norm_le_radius (x : Point 2) : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem kernel_le (x : Point 2) : kernel x ≤ (4 * Real.pi)⁻¹ * ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [kernel]
  · rw [kernel, mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (norm_pos_iff.mpr hx) (norm_le_radius x)) (by positivity)

theorem locallyIntegrable_kernel : LocallyIntegrable kernel (volume : Measure (Point 2)) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  refine locallyIntegrable_of_norm_le_rpow (C := (4 * Real.pi)⁻¹) (α := 1) (by rw [hd]; norm_num)
    (by rw [hd]; norm_num) (.of_forall fun x => ?_) ?_
  · rw [Real.norm_of_nonneg (kernel_nonneg x), Real.rpow_neg (norm_nonneg x), Real.rpow_one]
    exact kernel_le x
  · unfold kernel
    exact Measurable.aestronglyMeasurable (by fun_prop)

theorem kernel_back (x : Point 2) : kernel (back x) = kernel x := by
  have h (i : Fin 3) : back x i ^ 2 = x i ^ 2 := by
    rw [back_apply]
    linear_combination x i ^ 2 * turnSign_sq i
  simp only [kernel, h]

theorem kernel_neg (x : Point 2) : kernel (-x) = kernel x := by simp only [kernel, Pi.neg_apply, neg_sq]

/-- The Newton potential of a test. -/
def potential (F : RealTest) (x : Point 2) : ℝ := ∫ t, kernel t * F (x - t)

variable {F G : RealTest}

theorem potential_eq (F : RealTest) :
    potential F = kernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑F := rfl

theorem contDiff_potential (hF : HasCompactSupport (⇑F)) : ContDiff ℝ ∞ (potential F) := by
  rw [potential_eq]
  exact hF.contDiff_convolution_right _ locallyIntegrable_kernel (F.smooth ⊤)

theorem fderiv_potential (hF : HasCompactSupport (⇑F)) (i : Fin 3) (x : Point 2) :
    fderiv ℝ (potential F) x (Pi.single i 1) = potential (axisDerivative i F) x := by
  rw [potential_eq, (hF.hasFDerivAt_convolution_right _ locallyIntegrable_kernel (F.smooth 1) x).fderiv,
    convolution_precompR_apply _ locallyIntegrable_kernel (hF.fderiv ℝ)
      ((F.smooth 1).continuous_fderiv one_ne_zero)]
  rfl

theorem integrable_potential (hF : HasCompactSupport (⇑F)) (x : Point 2) :
    Integrable fun t => kernel t * F (x - t) :=
  hF.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrable_kernel F.continuous x

theorem potential_add (hF : HasCompactSupport (⇑F)) (hG : HasCompactSupport (⇑G)) (x : Point 2) :
    potential (F + G) x = potential F x + potential G x := by
  rw [potential, potential, potential, ← integral_add (integrable_potential hF x) (integrable_potential hG x)]
  exact integral_congr_ae (.of_forall fun t => mul_add _ _ _)

theorem potential_mirrorTest (F : RealTest) (x : Point 2) :
    potential (mirrorTest F) x = potential F (back x) := by
  rw [potential, potential, ← integral_back fun t => kernel t * F (back x - t)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change kernel t * F (back (x - t)) = kernel (back t) * F (back x - back t)
  rw [kernel_back, map_sub]

/-- The Newton pairing is the integral against the potential. -/
theorem newtonPair_eq (F G : RealTest) : newtonPair F G = ∫ x, potential F x * G x := by
  rw [newtonPair, integral_newton_pair]
  refine integral_congr_ae (.of_forall fun y => congrArg (· * G y) ?_)
  have h := integral_sub_left_eq_self (fun t => kernel t * F (y - t)) (volume : Measure (Point 2)) y
  rw [potential, ← h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change F x / _ = kernel (y - x) * F (y - (y - x))
  rw [sub_sub_cancel, kernel, div_eq_mul_inv, mul_comm (F x)]
  simp only [Pi.sub_apply, sub_sq_comm (y _)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
