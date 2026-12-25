module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Dilation and translation of one scalar window, as needed for the one-step
flat limits of large-charge/exponent.md. The Newton energy of the window scales
with the fifth power of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)

variable {r : ℝ}

def scaledWindow (χ : RealTest) (x : Point 2) (hr : 0 < r) : RealTest :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')) :
      Point 2 ≃L[ℝ] Point 2) χ).compSubConstCLM ℝ x

theorem scaledWindow_apply (χ : RealTest) (x : Point 2) (hr : 0 < r) (y : Point 2) :
    scaledWindow χ x hr y = χ (r⁻¹ • (y - x)) := by
  rw [scaledWindow,SchwartzMap.compSubConstCLM_apply]
  rfl

theorem scaledWindow_compact {χ : RealTest} (hχ : HasCompactSupport (⇑χ)) (x : Point 2)
    (hr : 0 < r) : HasCompactSupport (⇑(scaledWindow χ x hr)) := by
  obtain ⟨B,hB⟩ := hχ.isBounded.exists_norm_le
  refine HasCompactSupport.intro (isCompact_closedBall x (r * B)) fun y hy => ?_
  rw [scaledWindow_apply]
  by_contra h
  refine hy ?_
  have hb := hB _ (subset_tsupport _ h)
  rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr] at hb
  rwa [Metric.mem_closedBall,dist_eq_norm]

theorem newtonPair_scaledWindow (χ : RealTest) (x : Point 2) (hr : 0 < r) :
    newtonPair (scaledWindow χ x hr) (scaledWindow χ x hr) = r ^ 5 * newtonPair χ χ := by
  let Φ (p : Point 2 × Point 2) : ℝ := χ p.1 * χ p.2 / (4 * Real.pi * Real.sqrt
    (∑ i, (p.1 i - p.2 i) ^ 2))
  have he (p : Point 2 × Point 2) :
      scaledWindow χ x hr p.1 * scaledWindow χ x hr p.2 / (4 * Real.pi * Real.sqrt
        (∑ i, (p.1 i - p.2 i) ^ 2)) = r⁻¹ * Φ (r⁻¹ • (p - (x,x))) := by
    have hs : (∑ i, ((r⁻¹ • (p - (x,x))).1 i - (r⁻¹ • (p - (x,x))).2 i) ^ 2) =
        (r⁻¹) ^ 2 * ∑ i, (p.1 i - p.2 i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Pi.smul_apply,
        Pi.sub_apply,smul_eq_mul]
      ring
    simp only [Φ]
    rw [hs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hr.le),
      scaledWindow_apply,scaledWindow_apply]
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub]
    rw [mul_left_comm (4 * Real.pi),mul_div_assoc',mul_div_mul_left _ _ (inv_ne_zero hr.ne')]
  have hd : Module.finrank ℝ (Point 2 × Point 2) = 6 := by
    simp [Module.finrank_prod]
  have : (volume : Measure (Point 2 × Point 2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [newtonPair]
  simp only [he]
  rw [integral_const_mul,integral_sub_right_eq_self (fun p => Φ (r⁻¹ • p)) (x,x),
    Measure.integral_comp_inv_smul_of_nonneg volume Φ hr.le,hd,smul_eq_mul,← mul_assoc]
  refine congrArg (· * newtonPair χ χ) ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
