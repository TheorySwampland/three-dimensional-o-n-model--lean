module

public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Identifying conditional means by continuous tests and transferring
observed functions between equal marginals. See center-plane/short.md,
lines 26–30 and 46–61. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory Filter

variable {N : ℕ+} {U : Set Site} {μ ν : Measure (SpinConfiguration N)}
    {F G : SpinConfiguration N → ℝ}

section Marginal
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem map_keep_eq (ha : AgreesOn μ ν U) (τ : SpinConfiguration N) :
    μ.map (keep U τ) = ν.map (keep U τ) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro H
  have hk := (keep U τ).continuous.measurable
  rw [integral_map hk.aemeasurable H.continuous.aestronglyMeasurable,
    integral_map hk.aemeasurable H.continuous.aestronglyMeasurable]
  exact ha (H.toContinuousMap.comp (keep U τ)) fun _ _ he =>
    congrArg H (dependsOn_keep U τ he)

theorem measure_eq_of_agreesOn (ha : AgreesOn μ ν U) {E : Set (SpinConfiguration N)}
    (hE : MeasurableSet[observed N U] E) : μ E = ν E := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  have he : keep U τ ⁻¹' E = E := Set.ext fun σ => hE.2 _ _ (fun _ hx => keep_mem τ σ hx)
  have heq := congrArg (fun ρ : Measure (SpinConfiguration N) => ρ E) (map_keep_eq ha τ)
  simpa only [Measure.map_apply (keep U τ).continuous.measurable hE.1, he] using heq

theorem ae_iff_of_agreesOn (ha : AgreesOn μ ν U) {p : SpinConfiguration N → Prop}
    (hp : MeasurableSet[observed N U] {σ | p σ}) :
    (∀ᵐ σ ∂μ, p σ) ↔ ∀ᵐ σ ∂ν, p σ := by
  rw [ae_iff, ae_iff, measure_eq_of_agreesOn ha (E := {σ | ¬p σ}) hp.compl]

theorem integral_eq_of_agreesOn (ha : AgreesOn μ ν U) (hm : Measurable[observed N U] G) :
    (∫ σ, G σ ∂μ) = ∫ σ, G σ ∂ν := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  have he (σ : SpinConfiguration N) : G (keep U τ σ) = G σ :=
    dependsOn_of_observed hm (fun _ hx => keep_mem τ σ hx)
  have hg : Measurable G := hm.mono (observed_le N U) le_rfl
  have heq := congrArg (fun ρ => ∫ σ, G σ ∂ρ) (map_keep_eq ha τ)
  simpa only [integral_map (keep U τ).continuous.measurable.aemeasurable
    hg.aestronglyMeasurable, he] using heq

end Marginal

private theorem integral_density (hi : Integrable F μ) (hn : ∀ σ, 0 ≤ F σ)
    (H : C(SpinConfiguration N, ℝ)) :
    (∫ σ, H σ ∂μ.withDensity (fun σ => ENNReal.ofReal (F σ))) = ∫ σ, F σ * H σ ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

/-- Apply equality of finite positive measures to the two densities
`|F| + F` and `|F|`. This also works for merely integrable signed readings. -/
private theorem setIntegral_zero_of_tests (hi : Integrable F μ)
    (h : ∀ H : C(SpinConfiguration N, ℝ), DependsOn H U → (∫ σ, F σ * H σ ∂μ) = 0)
    {E : Set (SpinConfiguration N)} (hE : MeasurableSet[observed N U] E) :
    (∫ σ in E, F σ ∂μ) = 0 := by
  let w (σ : SpinConfiguration N) := |F σ| + F σ
  have hw : Integrable w μ := hi.abs.add hi
  have hn (σ : SpinConfiguration N) : 0 ≤ w σ :=
    neg_le_iff_add_nonneg.mp (neg_le_abs (F σ))
  have ha : AgreesOn (μ.withDensity fun σ => ENNReal.ofReal (w σ))
      (μ.withDensity fun σ => ENNReal.ofReal |F σ|) U := by
    intro H hd
    rw [integral_density hw hn, integral_density hi.abs (fun σ => abs_nonneg (F σ))]
    simp only [w, add_mul]
    rw [integral_add (hi.abs.mul_bdd H.continuous.aestronglyMeasurable
      (Eventually.of_forall H.norm_coe_le_norm)) (hi.mul_bdd H.continuous.aestronglyMeasurable
      (Eventually.of_forall H.norm_coe_le_norm)), h H hd, add_zero]
  have : IsFiniteMeasure (μ.withDensity fun σ => ENNReal.ofReal (w σ)) :=
    isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  have : IsFiniteMeasure (μ.withDensity fun σ => ENNReal.ofReal |F σ|) :=
    isFiniteMeasure_withDensity_ofReal hi.abs.hasFiniteIntegral
  have he := congrArg ENNReal.toReal (measure_eq_of_agreesOn ha hE)
  rw [withDensity_apply _ hE.1, withDensity_apply _ hE.1,
    ← integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict E) (f := w)
      (Eventually.of_forall hn) hw.integrableOn.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict E) (f := fun σ => |F σ|)
      (Eventually.of_forall fun _ => abs_nonneg _) hi.abs.integrableOn.aestronglyMeasurable] at he
  unfold w at he
  rw [integral_add hi.abs.integrableOn hi.integrableOn] at he
  exact add_eq_left.mp he

theorem condExp_eq_of_tests [IsFiniteMeasure μ] (hi : Integrable F μ) (hj : Integrable G μ)
    (hm : Measurable[observed N U] G)
    (h : ∀ H : C(SpinConfiguration N, ℝ), DependsOn H U →
      (∫ σ, F σ * H σ ∂μ) = ∫ σ, G σ * H σ ∂μ) :
    μ[F | observed N U] =ᵐ[μ] G := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (observed_le N U) hi
    (fun _ _ _ => hj.integrableOn) ?_ hm.stronglyMeasurable.aestronglyMeasurable).symm
  intro E hE _
  apply Eq.symm
  rw [← sub_eq_zero, ← integral_sub hi.integrableOn hj.integrableOn]
  refine setIntegral_zero_of_tests (hi.sub hj) ?_ hE
  intro H hd
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (hi.mul_bdd H.continuous.aestronglyMeasurable
    (Eventually.of_forall H.norm_coe_le_norm)) (hj.mul_bdd H.continuous.aestronglyMeasurable
    (Eventually.of_forall H.norm_coe_le_norm)), h H hd, sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
