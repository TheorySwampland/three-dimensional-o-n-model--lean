module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PoissonComparison
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the angular kernel against a finite Hausdorff measure.
The endpoint t = 1 is excluded only almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory Set Real

variable {ρ : Measure (Icc (0:ℝ) 1)} [IsFiniteMeasure ρ]

def poissonMixture (ρ : Measure (Icc (0:ℝ) 1)) (θ : ℝ) : ℝ :=
  ∫ t, poissonDensity t.val θ ∂ρ

theorem poissonMixture_even (ρ : Measure (Icc (0:ℝ) 1)) (θ : ℝ) :
    poissonMixture ρ (-θ) = poissonMixture ρ θ := by
  simp only [poissonMixture,poissonDensity_even]

theorem poissonMixture_nonneg (ρ : Measure (Icc (0:ℝ) 1)) (θ : ℝ) :
    0 ≤ poissonMixture ρ θ :=
  integral_nonneg fun t => poissonDensity_nonneg t.property.1 t.property.2 _

theorem measurable_poissonDensity :
    Measurable fun z : Icc (0:ℝ) 1 × ℝ => poissonDensity z.1.val z.2 := by
  unfold poissonDensity poissonDenom
  fun_prop

omit [IsFiniteMeasure ρ] in
theorem poisson_ae_lt_one (hρ : ρ {t | t.val = 1} = 0) : ∀ᵐ t ∂ρ, t.val < 1 := by
  have h : ∀ᵐ t ∂ρ, t.val ≠ 1 := by simpa [ae_iff] using hρ
  exact h.mono fun t ht => lt_of_le_of_ne t.property.2 ht

theorem integrable_poisson_prod (hρ : ρ {t | t.val = 1} = 0) :
    Integrable (fun z : Icc (0:ℝ) 1 × ℝ => poissonDensity z.1.val z.2)
      (ρ.prod (volume.restrict (Icc (-π) π))) := by
  refine (integrable_prod_iff measurable_poissonDensity.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [poisson_ae_lt_one hρ] with t ht
    exact (continuous_poissonDensity t.property.1 ht).continuousOn.integrableOn_compact isCompact_Icc
  · refine (integrable_const (1:ℝ)).congr ?_
    filter_upwards [poisson_ae_lt_one hρ] with t ht
    simp only [Real.norm_of_nonneg (poissonDensity_nonneg t.property.1 t.property.2 _),
      poisson_integral t.property.1 ht]

theorem integrableOn_poissonMixture (hρ : ρ {t | t.val = 1} = 0) :
    IntegrableOn (poissonMixture ρ) (Icc (-π) π) :=
  (integrable_poisson_prod hρ).integral_prod_right

theorem poissonMixture_mode (hρ : ρ {t | t.val = 1} = 0) (n : ℕ) :
    (∫ θ in Icc (-π) π, poissonMixture ρ θ • (circleMap 0 1 θ)^n) =
      (↑(∫ t, t.val^n ∂ρ) : ℂ) := by
  let G (t : Icc (0:ℝ) 1) (θ : ℝ) := poissonDensity t.val θ • (circleMap 0 1 θ)^n
  have hi : Integrable (Function.uncurry G) (ρ.prod (volume.restrict (Icc (-π) π))) := by
    apply (integrable_poisson_prod hρ).mono'
    · exact (measurable_poissonDensity.smul
        (((continuous_circleMap 0 1).comp continuous_snd).pow n).measurable).aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry,G,norm_smul,norm_pow,norm_circleMap_zero,
        abs_one,one_pow,mul_one]
      exact (Real.norm_of_nonneg (poissonDensity_nonneg z.1.property.1 z.1.property.2 _)).le
  calc
    _ = ∫ θ in Icc (-π) π, ∫ t, G t θ ∂ρ := by
      simp only [G,integral_smul_const,poissonMixture]
    _ = ∫ t, (∫ θ in Icc (-π) π, G t θ) ∂ρ := (integral_integral_swap hi).symm
    _ = _ := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [poisson_ae_lt_one hρ] with t ht
      exact (poisson_integral_mode t.property.1 ht n).trans (Complex.ofReal_pow _ _).symm

theorem integrable_poisson_arg {x : ℝ} (hx : x ∈ Ioc (0:ℝ) π) :
    Integrable (fun t => poissonDensity t.val x) ρ := by
  apply (integrable_const ((2*π)⁻¹ * (1 / ((1-Real.cos x)/2)))).mono'
  · exact (measurable_poissonDensity.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_of_nonneg (poissonDensity_nonneg t.property.1 t.property.2 _)]
    exact poissonDensity_bound t.property.1 hx

theorem poissonMixture_decreasing (hρ : ρ {t | t.val = 1} = 0) :
    AntitoneOn (poissonMixture ρ) (Ioc (0:ℝ) π) := by
  intro x hx y hy hxy
  apply integral_mono_ae (integrable_poisson_arg hy) (integrable_poisson_arg hx)
  filter_upwards [poisson_ae_lt_one hρ] with t ht
  exact poissonDensity_decreasing t.property.1 ht ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ hxy

theorem poissonMixture_weighted (hρ : ρ {t | t.val = 1} = 0) :
    MonotoneOn (fun x => x^2 * poissonMixture ρ x) (Ioc (0:ℝ) π) := by
  intro x hx y hy hxy
  simp only [poissonMixture,← integral_const_mul]
  apply integral_mono_ae ((integrable_poisson_arg hx).const_mul _)
    ((integrable_poisson_arg hy).const_mul _)
  filter_upwards [poisson_ae_lt_one hρ] with t ht
  exact poissonDensity_weighted t.property.1 ht hx hy hxy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
