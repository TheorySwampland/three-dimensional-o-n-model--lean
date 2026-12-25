module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Near
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic

/-! The Newton potential of a window of class `C ^ 2`: derivatives fall on the window, and
the Laplacian gives the window back, plateau/hit.md, (1), the lower half of the capacity
formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space laplacian divField contDiff_slope)
open Chain (newton)
open scoped Convolution

variable {f g : Space → ℝ} {x y : Space}

theorem locallyIntegrable_inv : LocallyIntegrable fun x : Space => ‖x‖⁻¹ := by
  have h := Newton.locallyIntegrable_kernel.smul (4 * Real.pi)
  refine h.congr (ae_of_all _ fun x => ?_)
  have hp : (4 * Real.pi) ≠ 0 := by positivity
  simp only [Newton.kernel, Pi.smul_apply, smul_eq_mul, mul_inv]
  field_simp

/-- The potential as an integral over the distance. -/
theorem newton_shift (f : Space → ℝ) (x : Space) : newton f x = ∫ w, ‖w‖⁻¹ * f (x - w) := by
  rw [newton, ← integral_sub_left_eq_self _ volume x]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only [sub_sub_cancel, mul_comm])

theorem newton_convolution (f : Space → ℝ) :
    newton f = (fun w : Space => ‖w‖⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := by
  funext x
  rw [newton_shift, convolution_def]
  rfl

theorem contDiff_newton {n : ℕ} (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) :
    ContDiff ℝ n (newton f) := by
  rw [newton_convolution]
  exact hc.contDiff_convolution_right _ locallyIntegrable_inv hf

theorem continuous_newton (hf : Continuous f) (hc : HasCompactSupport f) : Continuous (newton f) := by
  rw [newton_convolution]
  exact hc.continuous_convolution_right _ locallyIntegrable_inv hf

theorem compact_slope (hc : HasCompactSupport f) (i : Fin 3) : HasCompactSupport (Newton.slope f i) := by
  refine .of_support_subset_isCompact hc fun x hx => ?_
  by_contra h1
  refine hx ?_
  have h2 : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
    fun h3 => h1 (tsupport_fderiv_subset ℝ h3)
  rw [Newton.slope, h2]
  rfl

/-- A window against the kernel is integrable. -/
theorem integrable_newton (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) :
    Integrable fun y => f y * ‖x - y‖⁻¹ := by
  have h1 := hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) locallyIntegrable_inv hf x
  have h2 : Integrable fun w : Space => ‖w‖⁻¹ * f (x - w) := h1
  refine (h2.comp_sub_left x).congr (ae_of_all _ fun y => ?_)
  simp only [sub_sub_cancel, mul_comm]

/-- The derivatives of the potential fall on the window. -/
theorem slope_newton (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 3) :
    Newton.slope (newton f) i = newton (Newton.slope f i) := by
  funext x
  have h1 := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) locallyIntegrable_inv hf x
  have h2 := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR Space) locallyIntegrable_inv
      (hf.continuous_fderiv one_ne_zero) x
  rw [newton_convolution f, Newton.slope, h1.fderiv, convolution_def,
    ContinuousLinearMap.integral_apply h2, newton_shift]
  rfl

theorem laplacian_newton (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : Space) :
    laplacian (newton f) x = -(4 * Real.pi) * f x := by
  have h1 : laplacian (newton f) x = newton (laplacian f) x := by
    have h2 (i : Fin 3) : Newton.slope (Newton.slope (newton f) i) i x =
        newton (Newton.slope (Newton.slope f i) i) x := by
      rw [slope_newton (hf.of_le one_le_two) hc i, slope_newton (contDiff_slope hf i) (compact_slope hc i)]
    simp only [laplacian, divField, h2]
    have h3 (i : Fin 3) : Continuous (Newton.slope (Newton.slope f i) i) :=
      ((contDiff_slope hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    simp only [newton]
    rw [← integral_finsetSum _ fun i _ =>
      integrable_newton (h3 i) (compact_slope (compact_slope hc i) i) x]
    exact integral_congr_ae (ae_of_all _ fun y => (Finset.sum_mul _ _ _).symm)
  rw [h1, newton, ← Tensor.integral_laplacian_inv hf hc x]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [norm_sub_rev x y])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
