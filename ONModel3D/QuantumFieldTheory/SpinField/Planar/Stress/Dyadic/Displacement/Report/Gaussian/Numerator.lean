module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch

/-!
# A weighted magnetic reading on the white table
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S U : Ω → Table I} {F : Ω → ℝ} {M B : ℝ}

/-- Numerator of the posterior prediction in pure noise coordinates. -/
def numerator (μ : Measure Ω) (S : Ω → Table I) (F : Ω → ℝ) (z : Table I) :=
  ∫ σ, F σ * likelihood (S σ) z ∂μ

theorem measurable_observation (hS : Measurable S) :
    Measurable (fun p : Ω × Table I => likelihood (S p.1) p.2) :=
  likelihood_continuous.measurable.comp ((hS.comp measurable_fst).prodMk measurable_snd)

theorem integral_observation (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Measurable S) :
    Integrable (fun p : Ω × Table I => likelihood (S p.1) p.2) (μ.prod (law I)) := by
  refine (integrable_prod_iff (measurable_observation hS).aestronglyMeasurable).mpr
    ⟨.of_forall (fun σ => likelihood_integrable (S σ)), ?_⟩
  simp only [Real.norm_eq_abs, abs_of_pos (likelihood_pos _ _), likelihood_one]
  exact integrable_const _

theorem integral_weight (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Measurable S)
    (hF : Test F B) :
    Integrable (fun p : Ω × Table I => F p.1 * likelihood (S p.1) p.2) (μ.prod (law I)) :=
  (integral_observation μ hS).bdd_mul (hF.1.comp measurable_fst).aestronglyMeasurable (c := B)
    (.of_forall fun p => (Real.norm_eq_abs _).le.trans (hF.2 p.1))

theorem integral_numerator (hS : Measurable S) (hF : Test F B) :
    Integrable (numerator μ S F) (law I) :=
  (integral_weight μ hS hF).integral_prod_right

theorem numerator_mul_integrable (hS : Measurable S) (hF : Test F B)
    {f : Table I → ℝ} (hf : Test f M) :
    Integrable (fun z => numerator μ S F z * f z) (law I) :=
  (integral_numerator hS hF).mul_bdd hf.1.aestronglyMeasurable (c := M)
    (.of_forall fun z => (Real.norm_eq_abs _).le.trans (hf.2 z))

theorem numerator_read (hS : Measurable S) (hF : Test F B)
    {f : Table I → ℝ} (hf : Test f M) :
    (∫ z, numerator μ S F z * f z ∂law I) = ∫ σ, F σ * smooth f (S σ) ∂μ := by
  let g (σ : Ω) (z : Table I) := F σ * likelihood (S σ) z * f z
  have hi : Integrable (Function.uncurry g) (μ.prod (law I)) :=
    (integral_weight μ hS hF).mul_bdd (hf.1.comp measurable_snd).aestronglyMeasurable
      (c := M) (.of_forall fun p => (Real.norm_eq_abs _).le.trans (hf.2 p.2))
  have h₁ (z : Table I) :
      (∫ σ, g σ z ∂μ) = numerator μ S F z * f z :=
    integral_mul_const _ _
  have h₂ (σ : Ω) : (∫ z, g σ z ∂law I) = F σ * smooth f (S σ) := by
    simp only [g,mul_assoc,integral_const_mul,likelihood_read _ hf.1]
  have he := integral_integral_swap hi
  simp_rw [h₁,h₂] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
