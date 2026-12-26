module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Definition

/-! The planar Gaussian has Lebesgue density equal to the product of
the two one-dimensional densities. At zero variance it is a point mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

instance (v : ℝ) (a : ℂ) : IsProbabilityMeasure (gauss v a) :=
  (Measure.isProbabilityMeasure_map_iff Complex.measurableEquivRealProd.symm.measurable.aemeasurable).mpr
    inferInstance

theorem gauss_nonpos (hv : v ≤ 0) (a : ℂ) : gauss v a = Measure.dirac a := by
  rw [gauss, Real.toNNReal_of_nonpos hv, gaussianReal_zero_var, gaussianReal_zero_var,
    Measure.dirac_prod_dirac, Measure.map_dirac]
  rfl

theorem pdf_pos (hv : 0 < v) (a z : ℂ) : 0 < pdf v a z := by
  unfold pdf
  positivity

theorem continuous_pdf (v : ℝ) : Continuous (Function.uncurry (pdf v)) := by
  unfold Function.uncurry pdf
  fun_prop

theorem continuous_pdf_right (v : ℝ) (a : ℂ) : Continuous (pdf v a) :=
  (continuous_pdf v).comp (continuous_const.prodMk continuous_id)

theorem pdf_prod (hv : 0 < v) (a z : ℂ) :
    pdf v a z = gaussianPDFReal a.re v.toNNReal z.re * gaussianPDFReal a.im v.toNNReal z.im := by
  have he : -‖z-a‖^2/(2*v) = -(z.re-a.re)^2/(2*v) + -(z.im-a.im)^2/(2*v) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  simp only [pdf, he, Real.exp_add, gaussianPDFReal, Real.coe_toNNReal v hv.le]
  rw [mul_mul_mul_comm (Real.sqrt _)⁻¹, ← mul_inv, ← sq, Real.sq_sqrt (by positivity)]

theorem preserving_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hp : MeasurePreserving f μ ν)
    {g : X → ℝ≥0∞} {k : Y → ℝ≥0∞} (hk : Measurable k) (he : ∀ x, g x = k (f x)) :
    MeasurePreserving f (μ.withDensity g) (ν.withDensity k) := by
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs, ← hp.map_eq, setLIntegral_map hs hk hp.measurable]
  exact lintegral_congr he

theorem gauss_eq (hv : 0 < v) (a : ℂ) :
    gauss v a = volume.withDensity (fun z => ENNReal.ofReal (pdf v a z)) := by
  have hv' := (Real.toNNReal_pos.mpr hv).ne'
  rw [gauss, gaussianReal_of_var_ne_zero _ hv', gaussianReal_of_var_ne_zero _ hv',
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  refine (preserving_density (Complex.volume_preserving_equiv_real_prod.symm _)
    (continuous_pdf_right v a).measurable.ennreal_ofReal (fun p => ?_)).map_eq
  rw [pdf_prod hv, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

theorem measurable_gauss (v : ℝ) : Measurable (gauss v) := by
  rcases le_or_gt v 0 with hv | hv
  · rw [show gauss v = Measure.dirac from funext (gauss_nonpos hv)]
    exact Measure.measurable_dirac
  rw [show gauss v = fun a => volume.withDensity fun z => ENNReal.ofReal (pdf v a z) from
    funext (gauss_eq hv)]
  exact measurable_withDensity (f := fun a z => ENNReal.ofReal (pdf v a z))
    (continuous_pdf v).measurable.ennreal_ofReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_gauss (hv : 0 < v) (a : ℂ) (f : ℂ → E) :
    (∫ z, f z ∂gauss v a) = ∫ z, pdf v a z • f z := by
  rw [gauss_eq hv, integral_withDensity_eq_integral_toReal_smul
    (continuous_pdf_right _ _).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos hv _ _).le]

theorem integrable_gauss_iff (hv : 0 < v) (a : ℂ) (f : ℂ → E) :
    Integrable f (gauss v a) ↔ Integrable (fun z => pdf v a z • f z) := by
  rw [gauss_eq hv, integrable_withDensity_iff_integrable_smul'
    (continuous_pdf_right _ _).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos hv _ _).le]

theorem integrable_pdf (hv : 0 < v) (a : ℂ) : Integrable (pdf v a) := by
  simpa only [smul_eq_mul, mul_one] using
    (integrable_gauss_iff hv a _).mp (integrable_const (1:ℝ))

theorem integral_pdf (hv : 0 < v) (a : ℂ) : ∫ z, pdf v a z = 1 := by
  simpa only [smul_eq_mul, mul_one, integral_const, probReal_univ] using
    (integral_gauss hv a (fun _ => (1:ℝ))).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
