module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Profile
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The spectral bound by a multiple of the fifth power on the positive
axis is invariant under the dimension-three trace normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set
open scoped NNReal SchwartzMap

/-- The negative half-line has zero density. -/
def quintic (C : ℝ≥0) : Measure ℝ :=
  C • (volume.withDensity fun x : ℝ => ENNReal.ofReal (x ^ 5))

def rescale (σ : Measure ℝ) (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (6 * s)) • σ.map (fun x => Real.exp s * x)

instance quintic_sigmaFinite (C : ℝ≥0) : SigmaFinite (quintic C) := by
  unfold quintic
  infer_instance

instance quintic_diffuse (C : ℝ≥0) : NullSingletonClass (quintic C) := by
  constructor
  intro x
  rw [quintic, smul_apply, measure_singleton, smul_zero]

private theorem rescale_density (s : ℝ) :
    rescale (volume.withDensity fun x : ℝ => ENNReal.ofReal (x ^ 5)) s =
      (volume.withDensity fun x : ℝ => ENNReal.ofReal (x ^ 5)) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 5)) := by fun_prop
  have he : Real.exp (6 * s) = Real.exp s * Real.exp s ^ 5 := by
    rw [show 6 * s = s + 5 * s by ring, Real.exp_add]
    congr 1
    simpa using Real.exp_natCast_mul 5 s
  ext A hA
  rw [rescale, smul_apply, Measure.map_apply (by fun_prop) hA,
    withDensity_apply _ (hA.preimage (by fun_prop)), withDensity_apply _ hA]
  conv_rhs => rw [← Real.smul_map_volume_mul_left (Real.exp_pos s).ne',
    setLIntegral_smul_measure, setLIntegral_map hA hm (by fun_prop)]
  simp only [abs_of_pos (Real.exp_pos s), smul_eq_mul, he, mul_pow,
    ENNReal.ofReal_mul (Real.exp_pos s).le,
    ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos s).le 5),
    lintegral_const_mul _ hm, mul_assoc]

theorem rescale_quintic (C : ℝ≥0) (s : ℝ) : rescale (quintic C) s = quintic C := by
  unfold quintic rescale
  rw [Measure.map_smul _ (by fun_prop), smul_comm, ← rescale, rescale_density]

theorem rescale_le {σ : Measure ℝ} {C : ℝ≥0} (h : σ ≤ quintic C) (s : ℝ) :
    rescale σ s ≤ quintic C := by
  refine le_trans ?_ (rescale_quintic C s).le
  intro A
  unfold rescale
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Measure.map_mono (f := fun x => Real.exp s * x) h (by fun_prop) A) _

theorem quintic_integrable (C : ℝ≥0) (w : 𝓢(ℝ, ℝ)) : Integrable w (quintic C) := by
  apply Integrable.smul_measure_nnreal
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']
  refine (w.integrable_pow_mul volume 5).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (le_max_right _ 0)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs, ← abs_pow]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem quintic_laplace (C : ℝ≥0) :
    Integrable (fun x => Real.exp (-x)) (quintic C) := by
  apply Integrable.smul_measure_nnreal
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hi : IntegrableOn (fun x : ℝ => x ^ 5 * Real.exp (-x)) (Ioi 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_rpow (s := (5 : ℕ)) (by norm_num) (p := 1) zero_lt_one
  refine (hi.integrable_indicator measurableSet_Ioi).congr (.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx), ENNReal.toReal_ofReal (by positivity)]
  · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx),
      ENNReal.ofReal_of_nonpos (Odd.pow_nonpos (by decide : Odd 5) (le_of_not_gt hx))]
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
