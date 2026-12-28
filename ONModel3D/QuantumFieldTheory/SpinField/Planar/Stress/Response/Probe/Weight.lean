module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Average

/-! Testing an absolute first-moment error against an unbounded pair of
Gaussian reports. Two Cauchy–Schwarz inequalities retain the square
root of the original error using only a fourth moment for the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Posterior Posterior.Cluster


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G X : Ω → ℝ} {A B D : ℝ}

theorem square_le (h : Square μ F A) (hm : Measurable G)
    (he : ∀ p, |G p| ≤ D * |F p|) : Square μ G (D^2 * A) := by
  have hb (p) : G p ^ 2 ≤ D^2 * F p ^ 2 := by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he p) 2
  have hi := (h.integrable.const_mul (D^2)).mono_nonneg
    (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _) (.of_forall hb)
  refine ⟨hm, hi, (integral_mono hi (h.integrable.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.le (sq_nonneg _)

theorem square_sub (hf : Square μ F A) (hg : Square μ G B) :
    Square μ (fun p => F p - G p) (2 * (A+B)) := by
  have hm := hf.measurable.sub hg.measurable
  have hb (p) : (F p - G p) ^ 2 ≤ 2 * (F p ^ 2 + G p ^ 2) := by
    nlinarith [sq_nonneg (F p + G p)]
  have hu : Integrable (fun p => F p ^ 2 + G p ^ 2) μ := hf.integrable.add hg.integrable
  have hi := (hu.const_mul 2).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall hb)
  refine ⟨hm, hi, (integral_mono hi (hu.const_mul 2) hb).trans ?_⟩
  rw [integral_const_mul, integral_add hf.integrable hg.integrable]
  exact mul_le_mul_of_nonneg_left (add_le_add hf.le hg.le) zero_le_two

variable [IsProbabilityMeasure μ]

theorem weighted_abs (hf : Square μ F A) (hx : Square μ (fun p => X p ^ 2) B)
    (hd : (∫ p, |F p| ∂μ) ≤ D) :
    (∫ p, |F p * X p| ∂μ) ≤ Real.sqrt D * Real.sqrt (Real.sqrt A * Real.sqrt B) := by
  let f (p) := Real.sqrt |F p|
  have hs (p) : f p ^ 2 = |F p| := Real.sq_sqrt (abs_nonneg _)
  have hi : Integrable (fun p => f p ^ 2) μ := by
    simpa only [hs] using hf.mean_integrable.abs
  have ht : Integrable (fun p => |F p| ^ 2) μ := by simpa only [sq_abs] using hf.integrable
  have hj : Integrable (fun p => (f p * |X p|) ^ 2) μ := by
    simp only [mul_pow, hs, sq_abs]
    exact ((memLp_two_iff_integrable_sq hf.measurable.abs.aestronglyMeasurable).mpr ht).integrable_mul
      ((memLp_two_iff_integrable_sq hx.measurable.aestronglyMeasurable).mpr hx.integrable)
  have hw := OrderedPhase.Wick.abs_integral_mul_le_sqrt hi hj
  have hv := OrderedPhase.Wick.abs_integral_mul_le_sqrt ht hx.integrable
  have he (p) : f p * (f p * |X p|) = |F p * X p| := by
    rw [← mul_assoc, ← sq, hs, abs_mul]
  simp only [he, mul_pow, hs, sq_abs] at hw
  simp only [sq_abs] at hv
  exact (le_abs_self _).trans (hw.trans
    (mul_le_mul (Real.sqrt_le_sqrt hd) (Real.sqrt_le_sqrt
      ((le_abs_self _).trans (hv.trans (mul_le_mul (Real.sqrt_le_sqrt hf.le)
        (Real.sqrt_le_sqrt hx.le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
