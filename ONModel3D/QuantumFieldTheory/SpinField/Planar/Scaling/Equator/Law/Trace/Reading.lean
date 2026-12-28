module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Majorant
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Derivatives of a normalized spectral reading. Integrating in
logarithmic time before using Fubini exploits the invariant spectral
majorant and avoids choosing local envelopes for rescaled derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set
open scoped NNReal SchwartzMap

def generator (w : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  (6 : ℝ) • w + SchwartzMap.smulLeftCLM ℝ id (SchwartzMap.derivCLM ℝ ℝ w)

theorem generator_apply (w : 𝓢(ℝ, ℝ)) (x : ℝ) :
    generator w x = 6 * w x + x * deriv w x := by
  simp [generator, SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id,
    SchwartzMap.derivCLM_apply]

def weight (w : ℝ → ℝ) (s x : ℝ) : ℝ := Real.exp (6 * s) * w (Real.exp s * x)

theorem reading_rescale (σ : Measure ℝ) {w : ℝ → ℝ} (hw : Continuous w) (s : ℝ) :
    reading (rescale σ) w s = ∫ x, weight w s x ∂σ := by
  unfold reading rescale weight
  rw [integral_smul_measure, integral_map (by fun_prop) hw.aestronglyMeasurable,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, integral_const_mul]

theorem weight_deriv (w : 𝓢(ℝ, ℝ)) (s x : ℝ) :
    HasDerivAt (fun t => weight w t x) (weight (generator w) s x) s := by
  have ha := ((hasDerivAt_id' s).const_mul (6 : ℝ)).exp
  have hb := (w.hasDerivAt _).comp s ((Real.hasDerivAt_exp s).mul_const x)
  convert ha.mul hb using 1
  · rfl
  simp only [weight, generator_apply, Function.comp_apply]
  ring

variable {C : ℝ≥0} {σ : Measure ℝ}

theorem weight_integrable (h : σ ≤ quintic C) (w : 𝓢(ℝ, ℝ)) (s : ℝ) :
    Integrable (weight w s) σ := by
  have hi := (quintic_integrable C w).mono_measure (rescale_le h s)
  rw [rescale, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
    ENNReal.ofReal_ne_top] at hi
  exact (hi.comp_measurable (by fun_prop)).const_mul _

private theorem weight_bound (h : σ ≤ quintic C) (w : 𝓢(ℝ, ℝ)) (s : ℝ) :
    ∫ x, ‖weight w s x‖ ∂σ ≤ ∫ x, ‖w x‖ ∂quintic C := by
  have hb := integral_mono_measure (rescale_le h s)
    (.of_forall fun x => norm_nonneg (w x)) (quintic_integrable C w).norm
  change reading (rescale σ) (fun x => ‖w x‖) s ≤ _ at hb
  rw [reading_rescale σ w.continuous.norm] at hb
  simpa only [weight, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using hb

theorem reading_bound (h : σ ≤ quintic C) (w : 𝓢(ℝ, ℝ)) (s : ℝ) :
    ‖reading (rescale σ) w s‖ ≤ ∫ x, ‖w x‖ ∂quintic C := by
  rw [reading_rescale σ w.continuous]
  exact (norm_integral_le_integral_norm _).trans (weight_bound h w s)

private theorem weight_product (h : σ ≤ quintic C) (w : 𝓢(ℝ, ℝ)) (a b : ℝ) :
    Integrable (Function.uncurry (weight w)) ((volume.restrict (uIoc a b)).prod σ) := by
  have : SigmaFinite σ := Measure.sigmaFinite_of_le (quintic C) h
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  have hm : AEStronglyMeasurable (Function.uncurry (weight w))
      ((volume.restrict (uIoc a b)).prod σ) := by
    unfold Function.uncurry weight
    fun_prop
  refine (integrable_prod_iff hm).mpr ⟨.of_forall (weight_integrable h w), ?_⟩
  refine (integrable_const (∫ x, ‖w x‖ ∂quintic C)).mono' hm.norm.integral_prod_right'
    (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact weight_bound h w s

theorem reading_increment (h : σ ≤ quintic C) (w : 𝓢(ℝ, ℝ)) (a b : ℝ) :
    reading (rescale σ) w b - reading (rescale σ) w a =
      ∫ t in a..b, reading (rescale σ) (generator w) t := by
  have : SigmaFinite σ := Measure.sigmaFinite_of_le (quintic C) h
  simp only [reading_rescale σ (generator w).continuous, reading_rescale σ w.continuous]
  rw [intervalIntegral_integral_swap (weight_product h (generator w) a b),
    ← integral_sub (weight_integrable h w b) (weight_integrable h w a)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => weight_deriv w t x)
    (Continuous.intervalIntegrable (by unfold weight; fun_prop) _ _)).symm

theorem reading_continuous (h : σ ≤ quintic C) (w : 𝓢(ℝ, ℝ)) :
    Continuous (reading (rescale σ) w) := by
  let L : ℝ≥0 := ⟨∫ x, ‖generator w x‖ ∂quintic C, integral_nonneg fun _ => norm_nonneg _⟩
  refine (LipschitzWith.of_dist_le_mul (K := L) fun x y => ?_).continuous
  rw [dist_eq_norm, Real.dist_eq, reading_increment h w]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => reading_bound h _ t

theorem reading_deriv (h : σ ≤ quintic C) (w : 𝓢(ℝ, ℝ)) (s : ℝ) :
    HasDerivAt (reading (rescale σ) w) (reading (rescale σ) (generator w) s) s := by
  have hc := reading_continuous h (generator w)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : reading (rescale σ) w =
      (fun u => (∫ t in (0 : ℝ)..u, reading (rescale σ) (generator w) t) +
        reading (rescale σ) w 0) := funext fun u => sub_eq_iff_eq_add.mp (reading_increment h w 0 u)
  exact he.symm ▸ hd.add_const (reading (rescale σ) w 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
