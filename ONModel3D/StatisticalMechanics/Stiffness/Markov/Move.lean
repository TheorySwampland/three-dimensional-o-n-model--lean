module

public import ONModel3D.StatisticalMechanics.CenterPlane.Projection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditional means given the spins of a set, tested against a factor which
reads that set. A permutation of the sites which preserves the law carries
the conditional mean given one set to the one given its image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory
open CenterPlane

variable {N : ℕ+} {U V : Set Site} {μ : Measure (SpinConfiguration N)}
  {F G : SpinConfiguration N → ℝ}

theorem integral_mul_condExp [IsFiniteMeasure μ] (hF : Integrable F μ)
    (hG : StronglyMeasurable[observed N U] G) (hi : Integrable (F * G) μ) :
    (∫ σ, F σ * G σ ∂μ) = ∫ σ, (μ[F | observed N U]) σ * G σ ∂μ :=
  (integral_condExp (observed_le N U)).symm.trans
    (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hG hi hF))

theorem integrable_mul (hF : Integrable F μ) (T : C(SpinConfiguration N,ℝ)) :
    Integrable (F * ⇑T) μ :=
  hF.mul_bdd T.continuous.aestronglyMeasurable (.of_forall T.norm_coe_le_norm)

theorem stronglyMeasurable_of_dependsOn {T : C(SpinConfiguration N,ℝ)} (hT : DependsOn (⇑T) U) :
    StronglyMeasurable[observed N U] (⇑T) :=
  (measurable_observed T.continuous.measurable hT).stronglyMeasurable

/-- Read the spins after a permutation of the sites. -/
def reindex (e : Equiv.Perm Site) : C(SpinConfiguration N,SpinConfiguration N) :=
  ⟨fun σ => σ ∘ e,continuous_pi fun x => continuous_apply (e x)⟩

theorem reindex_symm (e : Equiv.Perm Site) (σ : SpinConfiguration N) :
    reindex e.symm (reindex e σ) = σ := by
  funext x
  exact congrArg σ (e.apply_symm_apply x)

theorem reindex_dependsOn {e : Equiv.Perm Site} (h : ∀ x, e x ∈ V ↔ x ∈ U) {Y : Type*}
    {f : SpinConfiguration N → Y} (hf : DependsOn f U) : DependsOn (fun σ => f (reindex e σ)) V :=
  fun _ _ he => hf fun x hx => he (e x) ((h x).mpr hx)

theorem measurable_reindex {e : Equiv.Perm Site} (h : ∀ x, e x ∈ V ↔ x ∈ U) :
    Measurable[observed N V,observed N U] (reindex (N := N) e) := fun _ hE =>
  ⟨(reindex e).continuous.measurable hE.1,fun _ _ he =>
    hE.2 _ _ fun x hx => he (e x) ((h x).mpr hx)⟩

theorem condExp_reindex [IsFiniteMeasure μ] (e : Equiv.Perm Site)
    (hp : MeasurePreserving (reindex (N := N) e) μ μ) (h : ∀ x, e x ∈ V ↔ x ∈ U)
    (hF : Integrable F μ) :
    μ[fun σ => F (reindex e σ) | observed N V] =ᵐ[μ]
      fun σ => (μ[F | observed N U]) (reindex e σ) := by
  have hE : Integrable (μ[F | observed N U]) μ := integrable_condExp
  refine condExp_eq_of_tests (hp.integrable_comp_of_integrable hF)
    (hp.integrable_comp_of_integrable hE)
    (stronglyMeasurable_condExp.measurable.comp (measurable_reindex h)) fun T hT => ?_
  let S : C(SpinConfiguration N,ℝ) := T.comp (reindex e.symm)
  have hS : DependsOn (⇑S) U := reindex_dependsOn (e := e.symm)
    (fun x => by rw [← h,e.apply_symm_apply]) hT
  have he (σ : SpinConfiguration N) : T σ = S (reindex e σ) :=
    congrArg T (reindex_symm e σ).symm
  have hm : MeasurableEmbedding (reindex (N := N) e) :=
    (reindex e).continuous.measurableEmbedding (Function.LeftInverse.injective (reindex_symm e))
  simp only [he]
  rw [hp.integral_comp hm fun σ => F σ * S σ,
    hp.integral_comp hm fun σ => (μ[F | observed N U]) σ * S σ]
  exact integral_mul_condExp hF (stronglyMeasurable_of_dependsOn hS) (integrable_mul hF S)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
