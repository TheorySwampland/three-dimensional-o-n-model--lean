module

public import ONModel3D.StatisticalMechanics.CenterPlane.Pin

/-! The uniform positive lower bound from center-plane/diamond.md,
lines 51–55, equation (4). The exterior observable is unchanged by
updating the extra sites in the finite window. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {Z : SpinConfiguration N → ℝ}

theorem integral_update_exterior (β : ℝ) (B : Finset Site) (G : C(SpinConfiguration N, ℝ))
    (hm : Measurable Z) (hd : DependsOn Z ((B : Set Site)ᶜ)) (σ : SpinConfiguration N) :
    (∫ τ, G τ * Z τ ∂(updateLaw β B σ).toMeasure) =
      (∫ η, G (fillRegion B σ η) * conditionalDensity β B σ η ∂reference N B) * Z σ := by
  have hZ (η : Pattern N B) : Z (fillRegion B σ η) = Z σ := by
    apply hd
    intro x hx
    exact dite_eq_right (show x ∉ B from hx)
  have hG : Measurable (fun τ => G τ * Z τ) := G.continuous.measurable.mul hm
  rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill B σ).aemeasurable hG.aestronglyMeasurable, integral_patternLaw]
  simp only [finiteExpectation, hZ, conditionalDensity, ← mul_div_assoc, integral_div]
  simp_rw [mul_right_comm _ (Z σ), integral_mul_const, mul_div_right_comm]

theorem exists_minorization (hg : IsGibbsState β μ) (B : Finset Site)
    (R : C(SpinConfiguration N, ℝ)) (hp : ∀ σ, 0 < R σ)
    (hm : Measurable Z) (hi : Integrable Z μ.toMeasure) (hz : ∀ σ, 0 ≤ Z σ)
    (hd : DependsOn Z ((B : Set Site)ᶜ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : C(SpinConfiguration N, ℝ), (∀ σ, 0 ≤ F σ) →
      (∀ σ, (∫ η, F (fillRegion B σ η) ∂reference N B) = 1) →
      c * (∫ σ, Z σ ∂μ.toMeasure) ≤ ∫ σ, F σ * R σ * Z σ ∂μ.toMeasure := by
  let w (p : SpinConfiguration N × Pattern N B) :=
    R (fillRegion B p.1 p.2) * conditionalDensity β B p.1 p.2
  have hw : Continuous w := continuous_pin_integrand β B R
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨(τ, fun y : ↥B => τ y.val), Set.mem_univ _⟩ hw.continuousOn
  refine ⟨w p, mul_pos (hp _) (conditionalDensity_pos _ _ _ _), ?_⟩
  intro F hF hnorm
  let G := F * R
  have hI : Integrable (fun σ => G σ * Z σ) μ.toMeasure :=
    hi.bdd_mul G.continuous.aestronglyMeasurable (ae_of_all _ G.norm_coe_le_norm)
  change w p * (∫ σ, Z σ ∂μ.toMeasure) ≤ ∫ σ, G σ * Z σ ∂μ.toMeasure
  rw [← integral_const_mul, integral_update_of_gibbs hg B hI]
  apply integral_mono (hi.const_mul _) (integrable_update_of_gibbs hg B hI)
  intro σ
  dsimp only
  rw [integral_update_exterior β B G hm hd]
  apply mul_le_mul_of_nonneg_right _ (hz σ)
  have hleft : Continuous (fun η => F (fillRegion B σ η) * w p) :=
    (F.continuous.comp (continuous_fill B σ)).mul continuous_const
  have hright : Continuous (fun η => G (fillRegion B σ η) * conditionalDensity β B σ η) :=
    (continuous_pin_integrand β B G).comp (continuous_const.prodMk continuous_id)
  calc
    w p = ∫ η, F (fillRegion B σ η) * w p ∂reference N B := by
      rw [integral_mul_const, hnorm, one_mul]
    _ ≤ _ := by
      refine integral_mono (hleft.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hright.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro η
      change F (fillRegion B σ η) * w p ≤ F (fillRegion B σ η) * R (fillRegion B σ η) *
        conditionalDensity β B σ η
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmin (Set.mem_univ (σ, η))) (hF _)

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
