module

public import ONModel3D.StatisticalMechanics.CenterPlane.Minorization
public import ONModel3D.StatisticalMechanics.CenterPlane.Cutoff

/-! The last step of the lower bound in center-plane/diamond.md,
lines 51–55. A zero in every section supplies normalized tests that
force the common nonnegative exterior factor to vanish. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

private theorem reference_normalized {B D : Finset Site} {F : C(Pattern N D, ℝ)}
    (hnorm : ∀ σ, (∫ η, observe F (fillRegion B σ η) ∂reference N B) = 1) :
    (∫ v, F v ∂reference N D) = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_gibbs N 0
  have h := integral_eq_one_of_normalized hρ hnorm
  rw [integral_windowDensity (resamplesWindow_of_gibbs hρ D)] at h
  simpa only [windowDensity_apply, conditionalDensity, weight, zero_mul, Real.exp_zero,
    integral_const, probReal_univ, one_smul, div_one, mul_one] using h

theorem ae_zero_of_completion (hg : IsGibbsState β μ) (B D : Finset Site)
    (R : C(SpinConfiguration N, ℝ)) (hp : ∀ σ, 0 < R σ)
    {Z : SpinConfiguration N → ℝ} (hm : Measurable Z) (hi : Integrable Z μ.toMeasure)
    (hz : ∀ σ, 0 ≤ Z σ) (hd : DependsOn Z ((B : Set Site)ᶜ))
    (u : C(Pattern N D, ℝ))
    (hu : ∀ σ, ∃ η : Pattern N B, observe u (fillRegion B σ η) = 0)
    (he : ∀ F : C(Pattern N D, ℝ),
      (∫ σ, observe F σ * R σ * Z σ ∂μ.toMeasure) = ∫ v, F v * u v ∂reference N D) :
    Z =ᵐ[μ.toMeasure] 0 := by
  obtain ⟨c, hc, hmin⟩ := exists_minorization hg B R hp hm hi hz hd
  have hud : DependsOn (⇑(observe u)) (D : Set Site) :=
    fun _ _ h => congrArg u (funext fun i => h i.val i.property)
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  have hbound (ε : ℝ) (hε : 0 < ε) : c * (∫ σ, Z σ ∂μ.toMeasure) ≤ ε := by
    obtain ⟨G, hG, hpG, hcut, hn⟩ := exists_cutoff (observe u) hud hu hε
    let F : C(Pattern N D, ℝ) := ⟨fun v => G (fillRegion D τ v),
      G.continuous.comp (continuous_fill D τ)⟩
    have heq : observe F = G := by
      ext σ
      change G (fillRegion D τ (fun i => σ i.val)) = G σ
      apply hG
      intro x hx
      rw [fillRegion, dite_eq_left (show x ∈ D from hx)]
    have hf : (∫ v, F v ∂reference N D) = 1 := by
      apply reference_normalized (B := B)
      rw [heq]
      exact hn
    refine (hmin G hpG hn).trans ?_
    rw [← heq, he F]
    calc
      _ ≤ ∫ v, ε * F v ∂reference N D := by
        refine integral_mono
          (f := fun v => F v * u v) (g := fun v => ε * F v)
          ((F.continuous.mul u.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((F.continuous.const_mul ε).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
        intro v
        have hv : observe u (fillRegion D τ v) = u v := by
          change u (fun i => fillRegion D τ v i.val) = u v
          simp [fillRegion]
        exact (show G (fillRegion D τ v) * u v ≤ ε * G (fillRegion D τ v) from by
          rw [← hv]
          exact hcut _)
      _ = ε := by rw [integral_const_mul, hf, mul_one]
  apply (integral_eq_zero_iff_of_nonneg hz hi).mp
  by_contra hne
  have hpos := mul_pos hc (lt_of_le_of_ne (integral_nonneg hz) (Ne.symm hne))
  exact (half_lt_self hpos).not_ge (hbound _ (half_pos hpos))

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
