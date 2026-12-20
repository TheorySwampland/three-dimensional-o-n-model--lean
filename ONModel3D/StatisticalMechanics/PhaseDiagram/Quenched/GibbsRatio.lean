module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.TorusRatio
public import ONModel3D.StatisticalMechanics.Specification

/-! The disjoint-window identity for the lower pressure comparison in
continuity/quenched.md, lines 29–33. The exterior factor may be any
continuous function of the exterior spins. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {N : ℕ+} {β b B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {I Λ : Finset Site} {F : SpinConfiguration N → ℝ}

theorem integral_gibbs_ratio (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    {W : Spin N → ℝ} (hW : Continuous W) (hWB : ∀ v, W v ∈ Set.Icc b B)
    (hb : 0 < b) (a : Site) (hF : Continuous F)
    (hd : DependsOn F ((fun x => a + x) '' (Λ : Set Site))ᶜ) :
    (∫ σ, conditionalRatio β Λ hW hWB hb (shift a σ) * F σ ∂ν.toMeasure) =
      ∫ σ, F σ ∂ν.toMeasure := by
  let R := conditionalRatio β Λ hW hWB hb
  let G : C(SpinConfiguration N, ℝ) := ⟨fun σ => F (shift (-a) σ),
    hF.comp (continuous_shift (-a))⟩
  have he (σ : SpinConfiguration N) (η : Pattern N Λ) : G (fillRegion Λ σ η) = G σ := by
    apply hd
    intro x hx
    have hn : -a + x ∉ Λ := fun h => hx ⟨-a + x, h, add_neg_cancel_left _ _⟩
    exact dite_eq_right hn
  have hr (σ : SpinConfiguration N) : resample β Λ (R * G) σ = G σ := by
    rw [resample, ← integral_patternLaw]
    simp only [ContinuousMap.mul_apply, he, integral_mul_const, integral_patternLaw]
    change resample β Λ (conditionalRatio β Λ hW hWB hb) σ * G σ = G σ
    rw [resample_conditionalRatio, one_mul]
  have hu := integral_update_of_gibbs hg Λ
    ((R * G).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [integral_updateLaw, hr] at hu
  have ht := (translationInvariant_iff ν).mp hν a
  have hs (σ : SpinConfiguration N) : G (shift a σ) = F σ := by
    change F (shift (-a) (shift a σ)) = F σ
    apply congrArg F
    funext x
    simp [shift]
  have hl := integral_translate a ν (R * G).continuous
  have hu' := integral_translate a ν G.continuous
  rw [ht, hu] at hl
  rw [ht] at hu'
  simpa only [ContinuousMap.mul_apply, hs] using hl.symm.trans hu'

theorem integral_gibbs_ratio_product (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    {W : Site → Spin N → ℝ} (hW : ∀ a, Continuous (W a))
    (hWB : ∀ a v, W a v ∈ Set.Icc b B) (hb : 0 < b)
    (hI : ∀ a ∈ I, ∀ c ∈ I, a ≠ c → ∀ x ∈ neighborhood Λ, ∀ y ∈ neighborhood Λ,
      a + x ≠ c + y)
    (hF : Continuous F) (hd : ∀ a ∈ I, DependsOn F ((fun x => a + x) '' (Λ : Set Site))ᶜ) :
    (∫ σ, (∏ a ∈ I, conditionalRatio β Λ (hW a) (hWB a) hb (shift a σ)) * F σ
      ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hi (u) (hu : u ∈ I) : u ∈ insert a I := Finset.mem_insert_of_mem hu
    have hm := Finset.mem_insert_self a I
    let G := fun σ => (∏ u ∈ I, conditionalRatio β Λ (hW u) (hWB u) hb (shift u σ)) * F σ
    have hc : Continuous G := (continuous_finsetProd I fun u _ =>
      (conditionalRatio β Λ (hW u) (hWB u) hb).continuous.comp (continuous_shift u)).mul hF
    have he : DependsOn G ((fun x => a + x) '' (Λ : Set Site))ᶜ := by
      intro σ τ h
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun u hu => ?_) (hd a hm h)
      apply dependsOn_conditionalRatio
      intro y hy
      apply h (u + y)
      rintro ⟨x, hx, hxy⟩
      exact hI a hm u (hi u hu) (fun e => ha (e.symm ▸ hu))
        x (subset_neighborhood Λ hx) y hy hxy
    simp only [Finset.prod_insert ha, mul_assoc]
    refine (integral_gibbs_ratio hν hg (hW a) (hWB a) hb a hc he).trans ?_
    exact ih (fun u hu v hv => hI u (hi u hu) v (hi v hv)) (fun u hu => hd u (hi u hu))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
