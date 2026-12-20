module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Conditional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusDLR

/-! A single factor of the comparison density in continuity/quenched.md, lines 39–43.
The periodic projection need only be injective on the neighborhood of
the sampled window. The exterior test may read the rest of the torus. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {N : ℕ+} {W : Spin N → ℝ} {b B : ℝ}

theorem dependsOn_conditionalRatio (β : ℝ) (Λ : Finset Site) (hW : Continuous W)
    (hWB : ∀ v, W v ∈ Set.Icc b B) (hb : 0 < b) :
    DependsOn (conditionalRatio β Λ hW hWB hb) (neighborhood Λ : Set Site) := by
  intro σ τ he
  by_cases hΛ : (0 : Site) ∈ Λ
  · have hc : conditional β Λ W σ = conditional β Λ W τ :=
      dependsOn_conditional β hΛ W fun x hx => he x (Finset.mem_sdiff.mp hx).1
    rw [conditionalRatio_apply, conditionalRatio_apply, hc, he 0 (subset_neighborhood Λ hΛ)]
  · have ho (ρ : SpinConfiguration N) : conditionalRatio β Λ hW hWB hb ρ = 1 := by
      rw [conditionalRatio_apply, conditional, ← integral_patternLaw]
      simp only [fillRegion, dite_eq_right hΛ, integral_const, probReal_univ, one_smul]
      exact div_self (hb.trans_le (hWB _).1).ne'
    rw [ho, ho]

variable {T : Type} [AddCommGroup T] [Fintype T] {π : Site →+ T} {Λ : Finset Site}
    {F : PeriodicConfig N T → ℝ}

theorem integral_torus_ratio (β : ℝ) (hp : Set.InjOn π (neighborhood Λ : Set Site))
    (hW : Continuous W) (hWB : ∀ v, W v ∈ Set.Icc b B) (hb : 0 < b) (a : T)
    (hF : Continuous F) (hd : DependsOn F ((fun x : Site => a + π x) '' (Λ : Set Site))ᶜ) :
    (∫ η, conditionalRatio β Λ hW hWB hb (extendPeriod π (torusShift a η)) * F η
      ∂(torusLaw N β π).toMeasure) = ∫ η, F η ∂(torusLaw N β π).toMeasure := by
  let R := conditionalRatio β Λ hW hWB hb
  let G := fun η => R (extendPeriod π (torusShift a η)) * F η - F η
  have hg : Continuous (fun η => conditionalRatio β Λ hW hWB hb
      (extendPeriod π (torusShift a η)) * F η) := (R.continuous.comp
    ((continuous_extendPeriod N π).comp (continuous_torusShift N a))).mul hF
  have hG : Continuous G := hg.sub hF
  apply sub_eq_zero.mp
  rw [← integral_sub (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hF.integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ η, G η ∂(torusLaw N β π).toMeasure) = 0
  rw [← (stationary_torusLaw N β π).integral_shift (-a) hG, integral_torusLaw]
  refine div_eq_zero_iff.mpr (.inl ?_)
  let j := patchEmbedding π Λ (hp.mono (subset_neighborhood Λ))
  apply integral_spinProduct_zero_of_overwrite j
  · exact ((hG.comp (continuous_torusShift N (-a))).mul
      (continuous_torusWeight N β π)).integrable_of_hasCompactSupport (.of_compactSpace _)
  intro σ
  obtain ⟨c, hc⟩ := factor_torusWeight β hp σ
  have ht (ξ : PeriodicConfig N T) : torusShift a (torusShift (-a) ξ) = ξ := by
    funext t
    simp [torusShift]
  have hf (η : Pattern N Λ) :
      F (torusShift (-a) (overwrite j σ η)) = F (torusShift (-a) σ) := by
    apply hd
    intro t h
    refine overwrite_outside j σ η (t := -a + t) ?_
    rintro ⟨i, hi⟩
    apply h
    refine ⟨i.val, i.property, ?_⟩
    change a + π i.val = t
    rw [show π i.val = -a + t from hi, add_neg_cancel_left]
  have hr (η : Pattern N Λ) :
      R (extendPeriod π (overwrite j σ η)) = R (fillRegion Λ (extendPeriod π σ) η) :=
    dependsOn_conditionalRatio β Λ hW hWB hb (extend_overwrite (subset_neighborhood Λ) hp σ η)
  have hz := integral_centered β Λ R (extendPeriod π σ)
  have h1 (τ : SpinConfiguration N) : resample β Λ R τ = 1 :=
    resample_conditionalRatio β Λ hW hWB hb τ
  simp only [h1] at hz
  have hz' := congrArg (fun z : ℝ => z * (F (torusShift (-a) σ) * c)) hz
  rw [zero_mul, ← integral_mul_const] at hz'
  refine Eq.trans ?_ hz'
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [G, ht, hf, hr]
  simp only [j, hc]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
