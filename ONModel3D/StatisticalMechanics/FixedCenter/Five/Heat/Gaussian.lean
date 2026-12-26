module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Definition
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Product Gaussian densities and integrable Gaussian readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {σ : ℝ}

theorem var_ne_zero (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (pow_pos hσ 2)).ne'

theorem pdf_nonneg (σ : ℝ) (x z : ι → ℝ) : 0 ≤ pdf σ x z :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem pdf_pos (hσ : 0 < σ) (x z : ι → ℝ) : 0 < pdf σ x z :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ (var_ne_zero hσ)

theorem continuous_pdf (σ : ℝ) :
    Continuous fun u : (ι → ℝ) × (ι → ℝ) => pdf σ u.1 u.2 := by
  unfold pdf gaussianPDFReal
  fun_prop

theorem pdf_le (σ : ℝ) (x z : ι → ℝ) : pdf σ x z ≤ pdf σ (0 : ι → ℝ) 0 := by
  refine Finset.prod_le_prod₀ (fun _ _ => gaussianPDFReal_nonneg _ _ _) fun i _ => ?_
  simp only [gaussianPDFReal, Pi.zero_apply, sub_zero, Real.coe_toNNReal _ (sq_nonneg σ)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (by simp [sq_nonneg])) (by positivity)

theorem map_noise (σ : ℝ) (x : ι → ℝ) :
    (noise ι).map (fun g => x + σ • g) =
      Measure.pi (fun i => gaussianReal (x i) (σ ^ 2).toNNReal) := by
  let f : ι → ℝ → ℝ := fun i y => x i + σ * y
  have h (i : ι) : (gaussianReal 0 1).map (f i) = gaussianReal (x i) (σ ^ 2).toNNReal := by
    change ((gaussianReal 0 1).map ((fun y => x i + y) ∘ (σ * ·))) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1
    exact Subtype.ext (Real.coe_toNNReal _ (sq_nonneg σ)).symm
  change (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun g i => f i (g i)) = _
  rw [Measure.pi_map_pi (f := f) (μ := fun _ => gaussianReal 0 1) (fun _ => by
    unfold f
    fun_prop)]
  exact congrArg Measure.pi (funext h)

theorem noise_density (hσ : 0 < σ) (x : ι → ℝ) :
    (noise ι).map (fun g => x + σ • g) =
      volume.withDensity (fun z => ENNReal.ofReal (pdf σ x z)) := by
  rw [map_noise]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi,
    Measure.restrict_pi_pi]
  have hi : Integrable (pdf σ x) (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod (f := fun i => gaussianPDFReal (x i) (σ ^ 2).toNNReal)
      fun _ => (integrable_gaussianPDFReal _ _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (pdf_nonneg _ _))]
  unfold pdf
  rw [integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (x i) (σ ^ 2).toNNReal),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun _ _ =>
    (gaussianReal_apply_eq_integral _ (var_ne_zero hσ) _).symm

theorem integrable_noise (ι : Type) [Fintype ι] : Integrable id (noise ι) := by
  have h : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  exact Integrable.of_eval fun i =>
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable h

variable {μ : Measure Ω} {W : Ω → ι → ℝ}

omit [Fintype ι] in
theorem measurable_read (hW : Measurable W) (σ : ℝ) : Measurable (read W σ) := by
  unfold read
  fun_prop

theorem probability_observed (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hW : Measurable W) (σ : ℝ) : IsProbabilityMeasure (observed μ W σ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_read hW σ).aemeasurable).mpr inferInstance

theorem integrable_read [IsFiniteMeasure μ] (hi : Integrable W μ) (σ : ℝ) :
    Integrable (read W σ) (μ.prod (noise ι)) :=
  (hi.comp_fst (noise ι)).add (((integrable_noise ι).comp_snd μ).smul σ)

theorem integrable_observed [IsFiniteMeasure μ] (hW : Measurable W) (hi : Integrable W μ)
    (σ : ℝ) : Integrable id (observed μ W σ) :=
  (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_read hW σ).aemeasurable).mpr (integrable_read hi σ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
