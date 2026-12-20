module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! Comparing two exterior configurations costs a surface term in the
logarithm of a conditional density. Averaging gives the same comparison
for any two laws resampling the window, including a periodic spin law
whose quotient is injective on the neighborhood of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory Pressure

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Ψ : SpinConfiguration N → ℝ}

theorem shell_card_le_boundary (r : ℕ) :
    ((shell r).card : ℝ) ≤ 62 * ((box (r+1) \ box r).card : ℝ) := by
  rw [Finset.card_sdiff_of_subset (box_succ r),Nat.cast_sub (Finset.card_le_card (box_succ r)),
    box_card,box_card]
  push_cast
  linarith only [shell_card_le r,Nat.cast_nonneg (α := ℝ) r]

/-- A change of the exterior contributes at most twice the shell energy
bound, once from the weight and once from its normalizing constant. -/
theorem conditionalDensity_le (β : ℝ) (r : ℕ) (σ τ : SpinConfiguration N)
    (η : Pattern N (box (r+1))) :
    conditionalDensity β (box (r+1)) σ η ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
        conditionalDensity β (box (r+1)) τ η := by
  let Λ := box (r+1)
  have he : β * energy N (incidentBonds Λ) (fillRegion Λ σ η) -
      β * energy N (incidentBonds Λ) (fillRegion Λ τ η) ≤ |β| * (2 * ((shell r).card : ℝ)) := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,energy_split,energy_split,energy_core_eq r σ τ η,add_sub_add_right_eq_sub]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_energy_le _ _) (abs_energy_le _ _))
  have hl (ρ : SpinConfiguration N) : Real.log (conditionalDensity β Λ ρ η) =
      β * energy N (incidentBonds Λ) (fillRegion Λ ρ η) - Real.log (Z β Λ ρ) := by
    change Real.log (weight β Λ (fun x => (ρ x).val) η / Z β Λ ρ) = _
    rw [weight_energy,Real.log_div (Real.exp_pos _).ne' (Z_pos _ _ _).ne',Real.log_exp]
  apply (Real.log_le_log_iff (conditionalDensity_pos _ _ _ _)
    (mul_pos (Real.exp_pos _) (conditionalDensity_pos _ _ _ _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (conditionalDensity_pos _ _ _ _).ne',Real.log_exp,hl,hl]
  have hs := mul_le_mul_of_nonneg_left (shell_card_le_boundary r) (abs_nonneg β)
  linarith only [he,hs,log_boundary β r τ σ]

theorem windowDensity_le (β : ℝ) (r : ℕ) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (η : Pattern N (box (r+1))) :
    windowDensity N (box (r+1)) (β,μ) η ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
        windowDensity N (box (r+1)) (β,ν) η := by
  let c := Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ))
  let f := fun σ => conditionalDensity β (box (r+1)) σ η
  have hc : Continuous f := (continuous_conditionalDensity N (box (r+1))).comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) : Integrable f ρ.toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (τ : SpinConfiguration N) : (∫ σ, f σ ∂μ.toMeasure) ≤ c * f τ := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (hi μ) (integrable_const (c * f τ))
        (fun σ => conditionalDensity_le β r σ τ η)
  rw [windowDensity_apply,windowDensity_apply]
  simpa only [integral_const,probReal_univ,one_smul,integral_const_mul] using
    integral_mono (integrable_const (∫ σ, f σ ∂μ.toMeasure)) ((hi ν).const_mul c) h

theorem integral_le_of_resamplesWindow (r : ℕ) (hμ : ResamplesWindow β (box (r+1)) μ)
    (hν : ResamplesWindow β (box (r+1)) ν) (hc : Continuous Ψ) (hn : ∀ σ, 0 ≤ Ψ σ)
    (hd : DependsOn Ψ (box (r+1) : Set Site)) :
    (∫ σ, Ψ σ ∂μ.toMeasure) ≤ Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
      ∫ σ, Ψ σ ∂ν.toMeasure := by
  let Λ := box (r+1)
  obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  let F : C(Pattern N Λ,ℝ) := ⟨_,hc.comp (continuous_fill Λ σ)⟩
  have he : Ψ = fun τ => observe F τ := by
    funext τ
    change Ψ τ = Ψ (fillRegion Λ σ (fun i => τ i.val))
    apply hd
    intro i hi
    rw [fillRegion,dite_eq_left (show i ∈ Λ from hi)]
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Integrable (fun η => F η * windowDensity N Λ (β,ρ) η) (reference N Λ) :=
    (F.continuous.mul (windowDensity N Λ (β,ρ)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [he,integral_windowDensity hμ F,integral_windowDensity hν F,← integral_const_mul]
  apply integral_mono (hi μ) ((hi ν).const_mul _)
  intro η
  exact (mul_le_mul_of_nonneg_left (windowDensity_le β r μ ν η)
    (show 0 ≤ F η from hn _)).trans_eq (mul_left_comm _ _ _)

/-- No invariance assumption on the Gibbs state is required. -/
theorem integral_le_torus {T : Type} [AddCommGroup T] [Fintype T] {q : Site →+ T}
    (hμ : IsGibbsState β μ) (r : ℕ) (hp : Set.InjOn q (neighborhood (box (r+1)) : Set Site))
    (hc : Continuous Ψ) (hn : ∀ σ, 0 ≤ Ψ σ) (hd : DependsOn Ψ (box (r+1) : Set Site)) :
    (∫ σ, Ψ σ ∂μ.toMeasure) ≤ Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
      ∫ σ, Ψ σ ∂(torusState N β q).toMeasure := by
  refine integral_le_of_resamplesWindow r (resamplesWindow_of_gibbs hμ _) ?_ hc hn hd
  intro F
  have hi : Set.InjOn q (↑(neighborhood (box (r+1)) ∪ box (r+1)) : Set Site) := by
    rwa [Finset.union_eq_left.mpr (subset_neighborhood _)]
  exact integral_resample_torus β hi F

theorem eventually_integral_le_torus (hμ : IsGibbsState β μ) (r : ℕ)
    (hc : Continuous Ψ) (hn : ∀ σ, 0 ≤ Ψ σ) (hd : DependsOn Ψ (box (r+1) : Set Site)) :
    ∀ᶠ k in atTop, (∫ σ, Ψ σ ∂μ.toMeasure) ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
        ∫ σ, Ψ σ ∂(torusState N β (dyadicProjection k)).toMeasure := by
  filter_upwards [eventually_injOn_dyadic (neighborhood (box (r+1)))] with k hk
  exact integral_le_torus hμ r hk hc hn hd

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
