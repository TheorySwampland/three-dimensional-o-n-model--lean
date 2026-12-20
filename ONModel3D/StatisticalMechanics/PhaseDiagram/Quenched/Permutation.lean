module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus

/-! Coordinate changes for the axis argument of continuity/marginal.md, line 38,
and continuity/tail.md, lines 65–80. Reindex the window and the exterior
together, so the original Gibbs law need not have permutation symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def permSite (e : Equiv.Perm (Fin 3)) (x : Site) : Site := fun i => x (e.symm i)

theorem permSite_add (e : Equiv.Perm (Fin 3)) (x y : Site) :
    permSite e (x + y) = permSite e x + permSite e y := rfl

theorem permSite_zero (e : Equiv.Perm (Fin 3)) : permSite e 0 = 0 := rfl

theorem permSite_step (e : Equiv.Perm (Fin 3)) (j : Fin 3) :
    permSite e (Pi.single j 1) = Pi.single (e j) 1 := by
  funext i
  simp only [permSite, Pi.single_apply, e.symm_apply_eq]

def permSiteEquiv (e : Equiv.Perm (Fin 3)) : Equiv.Perm Site :=
  Equiv.arrowCongr e (Equiv.refl ℤ)

theorem permSiteEquiv_apply (e : Equiv.Perm (Fin 3)) (x : Site) :
    permSiteEquiv e x = permSite e x := rfl

def permSpins (e : Equiv.Perm (Fin 3)) (σ : SpinConfiguration N) : SpinConfiguration N :=
  fun x => σ (permSite e x)

theorem continuous_permSpins (e : Equiv.Perm (Fin 3)) : Continuous (permSpins (N := N) e) :=
  continuous_pi fun x => continuous_apply (permSite e x)

theorem shift_permSpins (e : Equiv.Perm (Fin 3)) (a : Site) (σ : SpinConfiguration N) :
    shift a (permSpins e σ) = permSpins e (shift (permSite e a) σ) := rfl

def permLaw (e : Equiv.Perm (Fin 3)) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) := μ.map (permSpins e)

theorem integral_permLaw (e : Equiv.Perm (Fin 3)) (μ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(permLaw e μ).toMeasure) = ∫ σ, F (permSpins e σ) ∂μ.toMeasure :=
  integral_map (continuous_permSpins e).measurable.aemeasurable hF.aestronglyMeasurable

theorem stationary_permLaw (ht : IsTranslationInvariant μ) (e : Equiv.Perm (Fin 3)) :
    IsTranslationInvariant (permLaw e μ) := by
  apply (translationInvariant_iff _).mpr
  intro a
  have he : translate a (permLaw e μ) = permLaw e (translate (permSite e a) μ) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [translate, permLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_shift _).measurable (continuous_permSpins _).measurable,
      Measure.map_map (continuous_permSpins _).measurable (continuous_shift _).measurable]
    rfl
  rw [he, (translationInvariant_iff μ).mp ht]

def permRegion (e : Equiv.Perm (Fin 3)) (Λ : Finset Site) : Finset Site :=
  Λ.map (permSiteEquiv e).toEmbedding

theorem mem_permRegion (e : Equiv.Perm (Fin 3)) {Λ : Finset Site} (x : Site) :
    permSite e x ∈ permRegion e Λ ↔ x ∈ Λ :=
  Finset.mem_map' (permSiteEquiv e).toEmbedding

def permIndex (e : Equiv.Perm (Fin 3)) (Λ : Finset Site) : ↥Λ ≃ ↥(permRegion e Λ) :=
  Finset.equivMap (permSiteEquiv e).toEmbedding Λ

theorem permSpins_fill (e : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (σ : SpinConfiguration N) (η : Pattern N (permRegion e Λ)) :
    fillRegion Λ (permSpins e σ) (η ∘ permIndex e Λ) =
      permSpins e (fillRegion (permRegion e Λ) σ η) := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [permSpins, fillRegion, dite_eq_left hx, dite_eq_left ((mem_permRegion e x).mpr hx)]
    rfl
  · simp [permSpins, fillRegion, mem_permRegion, hx]

private theorem integral_permPattern (e : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (F : Pattern N Λ → ℝ) :
    (∫ η, F (η ∘ permIndex e Λ) ∂reference N (permRegion e Λ)) = ∫ η, F η ∂reference N Λ :=
  integral_spinProduct_reindex (permIndex e Λ) F

private theorem weight_perm (β : ℝ) (e : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (σ : SpinConfiguration N) (η : Pattern N (permRegion e Λ)) :
    weight β Λ (fun x => (permSpins e σ x).val) (η ∘ permIndex e Λ) =
      weight β (permRegion e Λ) (fun x => (σ x).val) η := by
  rw [weight_fill, weight_fill, permSpins_fill]
  apply congrArg Real.exp
  apply congrArg (β * ·)
  refine Finset.sum_equiv (Equiv.prodCongr (permSiteEquiv e) e) ?_ ?_
  · rintro ⟨x,j⟩
    change (x, j) ∈ incidentBonds Λ ↔ (permSite e x, e j) ∈ incidentBonds (permRegion e Λ)
    simp only [mem_incident, target, ← permSite_step, ← permSite_add, mem_permRegion]
  · rintro ⟨x,j⟩ _
    simp only [permSpins, permSite_add, permSite_step]
    rfl

theorem resample_permSpins (β : ℝ) (e : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    resample β Λ F (permSpins e σ) =
      resample β (permRegion e Λ) (F.comp ⟨_, continuous_permSpins e⟩) σ := by
  unfold resample finiteExpectation
  dsimp only
  rw [← integral_permPattern e Λ, ← integral_permPattern e Λ
    (weight β Λ (fun x => (permSpins e σ x).val))]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, permSpins_fill, weight_perm]

theorem gibbs_permLaw (hg : IsGibbsState β μ) (e : Equiv.Perm (Fin 3)) :
    IsGibbsState β (permLaw e μ) := by
  rw [isGibbsState_iff]
  intro Λ S F
  let G : C(Pattern N (permRegion e S), ℝ) :=
    ⟨fun η => F (η ∘ permIndex e S),
      F.continuous.comp (continuous_pi fun i => continuous_apply (permIndex e S i))⟩
  rw [integral_permLaw e μ (observe F).continuous,
    integral_permLaw e μ (continuous_resample β Λ (observe F))]
  simp only [resample_permSpins]
  exact hg (permRegion e Λ) (permRegion e S) G

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
