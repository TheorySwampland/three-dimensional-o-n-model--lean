module

public import ONModel3D.StatisticalMechanics.CenterPlane.Turn
public import ONModel3D.StatisticalMechanics.CenterPlane.Geometry
public import ONModel3D.StatisticalMechanics.CenterPlane.Projection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Changes of variables in the plane conditional expectation,
center-plane/short.md, lines 46–54. The denominator is determined by the
plane law and the numerator transforms by the same density. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory Filter

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {D : Finset Site}

theorem measurable_turn_observed (U : Set Site) (D : Finset Site) (g : Site → Rot N) :
    @Measurable _ _ (observed N U) (observed N U) (turn D g) := by
  intro E hE
  refine ⟨(continuous_turn D g).measurable hE.1, fun σ τ he => hE.2 _ _ ?_⟩
  intro x hx
  simp only [turn, he x hx]

section Marginal
variable {μ ν : Measure (SpinConfiguration N)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U : Set Site} {F : SpinConfiguration N → ℝ}

theorem integrable_iff_of_agreesOn (ha : AgreesOn μ ν U) (hm : Measurable[observed N U] F) :
    Integrable F μ ↔ Integrable F ν := by
  have hf : Measurable F := hm.mono (observed_le N U) le_rfl
  have he : μ.map F = ν.map F := by
    ext E hE
    rw [Measure.map_apply hf hE, Measure.map_apply hf hE]
    exact measure_eq_of_agreesOn ha (hm hE)
  change Integrable (id ∘ F) μ ↔ Integrable (id ∘ F) ν
  rw [← integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable,
    ← integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable, he]

theorem setIntegral_eq_of_agreesOn (ha : AgreesOn μ ν U) (hm : Measurable[observed N U] F)
    {E : Set (SpinConfiguration N)} (hE : MeasurableSet[observed N U] E) :
    (∫ σ in E, F σ ∂μ) = ∫ σ in E, F σ ∂ν := by
  rw [← integral_indicator hE.1, ← integral_indicator hE.1]
  exact integral_eq_of_agreesOn ha (hm.indicator hE)

end Marginal

variable {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem setIntegral_turn (hg : IsGibbsState β μ) (D : Finset Site) (g : Site → Rot N)
    {F : SpinConfiguration N → ℝ} (hm : Measurable F)
    {E : Set (SpinConfiguration N)} (hE : MeasurableSet E) :
    (∫ σ in E, F (turn D g σ) * changeWeight β D g σ ∂μ.toMeasure) =
      ∫ σ in turn D (fun y => (g y).symm) ⁻¹' E, F σ ∂μ.toMeasure := by
  have he := (continuous_turn D (fun y => (g y).symm)).measurable hE
  rw [← integral_indicator hE, ← integral_indicator he,
    integral_turn_measurable hg D g (hm.indicator he)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  by_cases h : σ ∈ E <;> simp [Set.indicator, turn_inverse, h]

private theorem integrable_turn_weight (hg : IsGibbsState β μ) (D : Finset Site)
    (g : Site → Rot N) {F : SpinConfiguration N → ℝ} (hm : Measurable F)
    (hi : Integrable F μ.toMeasure) :
    Integrable ((F ∘ turn D g) * ⇑(changeWeight β D g)) μ.toMeasure := by
  have h : Integrable (F ∘ turn D g) (reweight μ.toMeasure (changeWeight β D g)) := by
    apply (integrable_map_measure hm.aestronglyMeasurable (continuous_turn D g).aemeasurable).mp
    rwa [map_turn_reweight hg]
  rw [reweight, integrable_withDensity_iff (changeWeight β D g).continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  change Integrable (fun σ => (F ∘ turn D g) σ * changeWeight β D g σ) μ.toMeasure
  simpa only [ENNReal.toReal_ofReal (changeWeight_pos β D g _).le] using h

theorem condExp_changeWeight (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (plane k))
    (_hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    μ.toMeasure[⇑(changeWeight β D g) | observed N (plane k)] =ᵐ[μ.toMeasure]
      ν.toMeasure[⇑(changeWeight β D g) | observed N (plane k)] := by
  let W := changeWeight β D g
  have hm : Measurable[observed N (plane k)] (ν.toMeasure[⇑W | observed N (plane k)]) :=
    stronglyMeasurable_condExp.measurable
  have hi := (integrable_iff_of_agreesOn ha hm).mpr integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (observed_le N (plane k))
    (W.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ _ _ => hi.integrableOn) ?_ hm.stronglyMeasurable.aestronglyMeasurable).symm
  intro E hE _
  rw [setIntegral_eq_of_agreesOn ha hm hE, setIntegral_condExp (observed_le N (plane k))
    (W.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hE]
  have he := measurable_turn_observed (plane k) D (fun y => (g y).symm) hE
  have hν := setIntegral_turn hs D g (F := fun _ => 1) measurable_const hE.1
  have hμ := setIntegral_turn hg D g (F := fun _ => 1) measurable_const hE.1
  simpa only [one_mul] using hν.trans
    ((setIntegral_eq_of_agreesOn ha measurable_const he).symm.trans hμ.symm)

theorem condExp_turn_measurable (hg : IsGibbsState β μ) (k : Fin 3) (D : Finset Site)
    (g : Site → Rot N) {F : SpinConfiguration N → ℝ} (hF : Measurable F)
    (hf : Integrable F μ.toMeasure) :
    μ.toMeasure[(F ∘ turn D g) * ⇑(changeWeight β D g) | observed N (plane k)] =ᵐ[μ.toMeasure]
      (μ.toMeasure[F | observed N (plane k)] ∘ turn D g) *
        μ.toMeasure[⇑(changeWeight β D g) | observed N (plane k)] := by
  let Q := μ.toMeasure[F | observed N (plane k)]
  have hm : Measurable[observed N (plane k)] Q := stronglyMeasurable_condExp.measurable
  have hq : Measurable Q := hm.mono (observed_le N _) le_rfl
  have hi := integrable_turn_weight hg D g hq integrable_condExp
  have hs : StronglyMeasurable[observed N (plane k)] (Q ∘ turn D g) :=
    hm.stronglyMeasurable.comp_measurable (measurable_turn_observed _ D g)
  refine EventuallyEq.trans ?_ (condExp_mul_of_stronglyMeasurable_left hs hi
    ((changeWeight β D g).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (observed_le N (plane k))
    (integrable_turn_weight hg D g hF hf)
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  intro E hE _
  rw [setIntegral_condExp (observed_le N (plane k)) hi hE]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [setIntegral_turn hg D g hq hE.1, setIntegral_turn hg D g hF hE.1]
  exact setIntegral_condExp (observed_le N (plane k)) hf
    (measurable_turn_observed _ D (fun y => (g y).symm) hE)

theorem condExp_turn (hg : IsGibbsState β μ) (_hD : (D : Set Site) ⊆ plane k)
    (g : Site → Rot N) (F : C(SpinConfiguration N, ℝ)) :
    μ.toMeasure[(⇑F ∘ turn D g) * ⇑(changeWeight β D g) | observed N (plane k)] =ᵐ[μ.toMeasure]
      (μ.toMeasure[⇑F | observed N (plane k)] ∘ turn D g) *
        μ.toMeasure[⇑(changeWeight β D g) | observed N (plane k)] :=
  condExp_turn_measurable hg k D g F.continuous.measurable
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
