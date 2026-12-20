module

public import ONModel3D.StatisticalMechanics.GibbsLimit

/-! Fixed-window densities. One resampling identity on a window gives an
explicit continuous density there, with uniform dependence on the weak law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Λ : Finset Site} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Density of the conditional distribution in the window, relative to the
independent uniform spins. -/
def conditionalDensity (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (η : Pattern N Λ) : ℝ :=
  weight β Λ (fun x => (σ x).val) η /
    ∫ ξ, weight β Λ (fun x => (σ x).val) ξ ∂reference N Λ

theorem conditionalDensity_pos (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (η : Pattern N Λ) : 0 < conditionalDensity β Λ σ η :=
  div_pos (Real.exp_pos _) (partition_pos _ _ _)

theorem continuous_conditionalDensity (N : ℕ+) (Λ : Finset Site) :
    Continuous fun p : (ℝ × SpinConfiguration N) × Pattern N Λ =>
      conditionalDensity p.1.1 Λ p.1.2 p.2 := by
  let w (p : ℝ × SpinConfiguration N) := weight p.1 Λ (fun x => (p.2 x).val)
  have hw : Continuous w.uncurry :=
    continuous_weight_param (N := N) (Λ := Λ)
      (b := fun p : (ℝ × SpinConfiguration N) × Pattern N Λ => fun x => (p.1.2 x).val)
      (continuous_fst.comp continuous_fst)
      (continuous_pi fun x => continuous_subtypeVal.comp
        ((continuous_apply x).comp (continuous_snd.comp continuous_fst))) continuous_snd
  have hz : Continuous fun p => ∫ ξ, w p ξ ∂reference N Λ := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference N Λ) hw isCompact_univ
  exact hw.div (hz.comp continuous_fst) fun p =>
    (partition_pos p.1.1 Λ (fun x => (p.1.2 x).val)).ne'

/-- Average the conditional density against a configuration law, retaining
the topology of uniform convergence in the pattern. -/
def windowDensity (N : ℕ+) (Λ : Finset Site) :
    C(ℝ × ProbabilityMeasure (SpinConfiguration N), C(Pattern N Λ, ℝ)) := by
  let G : C((ℝ × Pattern N Λ) × SpinConfiguration N, ℝ) :=
    ⟨fun p => conditionalDensity p.1.1 Λ p.2 p.1.2,
      (continuous_conditionalDensity N Λ).comp
        (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))⟩
  refine ContinuousMap.curry ⟨fun p => ∫ σ, conditionalDensity p.1.1 Λ σ p.2 ∂p.1.2.toMeasure,
    continuous_iff_continuousAt.mpr fun p => ?_⟩
  exact tendsto_integral_joint
    (((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto p)
    ((continuous_snd.comp continuous_fst).tendsto p) G

theorem windowDensity_apply (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (η : Pattern N Λ) :
    windowDensity N Λ (β,ν) η = ∫ σ, conditionalDensity β Λ σ η ∂ν.toMeasure := rfl

theorem windowDensity_nonneg (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (η : Pattern N Λ) : 0 ≤ windowDensity N Λ (β,ν) η :=
  integral_nonneg fun σ => (conditionalDensity_pos β Λ σ η).le

/-- Here only cylinder tests on the resampled set itself are required. -/
def ResamplesWindow (β : ℝ) (Λ : Finset Site)
    (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ F : C(Pattern N Λ, ℝ), (∫ σ, observe F σ ∂ν.toMeasure) =
    ∫ σ, resample β Λ (observe F) σ ∂ν.toMeasure

theorem resamplesWindow_of_gibbs (h : IsGibbsState β ν) (Λ : Finset Site) :
    ResamplesWindow β Λ ν := h Λ Λ

theorem integral_windowDensity (h : ResamplesWindow β Λ ν) (F : C(Pattern N Λ, ℝ)) :
    (∫ σ, observe F σ ∂ν.toMeasure) =
      ∫ η, F η * windowDensity N Λ (β,ν) η ∂reference N Λ := by
  let g (σ : SpinConfiguration N) (η : Pattern N Λ) := F η * conditionalDensity β Λ σ η
  have hg : Continuous g.uncurry :=
    (F.continuous.comp continuous_snd).mul ((continuous_conditionalDensity N Λ).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  rw [h F]
  calc
    _ = ∫ σ, ∫ η, g σ η ∂reference N Λ ∂ν.toMeasure := by
      apply integral_congr_ae
      filter_upwards with σ
      have hfill (η : Pattern N Λ) : observe F (fillRegion Λ σ η) = F η := by
        change F (fun i => fillRegion Λ σ η i.val) = F η
        simp [fillRegion]
      simp only [g, conditionalDensity, resample, finiteExpectation, hfill,
        ← mul_div_assoc, integral_div]
    _ = ∫ η, ∫ σ, g σ η ∂ν.toMeasure ∂reference N Λ :=
      integral_integral_swap (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    _ = _ := by simp only [g, windowDensity_apply, integral_const_mul]
theorem integral_windowDensity_one (h : ResamplesWindow β Λ ν) :
    (∫ η, windowDensity N Λ (β,ν) η ∂reference N Λ) = 1 := by
  simpa [observe] using (integral_windowDensity h 1).symm

theorem marginal_eq_withDensity (h : ResamplesWindow β Λ ν) :
    ν.toMeasure.map (Λ.restrict (π := fun _ => Spin N)) =
      (reference N Λ).withDensity (fun η => ENNReal.ofReal (windowDensity N Λ (β,ν) η)) := by
  let D := windowDensity N Λ (β,ν)
  have hp : 0 ≤ᵐ[reference N Λ] D := Eventually.of_forall (windowDensity_nonneg β ν)
  have hi : Integrable D (reference N Λ) :=
    D.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have : IsProbabilityMeasure ((reference N Λ).withDensity fun η => ENNReal.ofReal (D η)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hp, integral_windowDensity_one h,
      ENNReal.ofReal_one]
  have hr : Measurable (Λ.restrict (π := fun _ => Spin N)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map hr.aemeasurable F.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul D.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (integral_windowDensity h F.toContinuousMap).trans ?_
  apply integral_congr_ae
  filter_upwards with η
  rw [ENNReal.toReal_ofReal (windowDensity_nonneg β ν η), smul_eq_mul, mul_comm]
  rfl

/-- The identity extends from continuous tests to every Borel test, using the
usual convention for nonintegrable Bochner integrals. -/
theorem integral_window (h : ResamplesWindow β Λ ν) {F : Pattern N Λ → ℝ} (hF : Measurable F) :
    (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure) =
      ∫ η, F η * windowDensity N Λ (β,ν) η ∂reference N Λ := by
  have hr : Measurable (Λ.restrict (π := fun _ => Spin N)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  change (∫ σ, F (Λ.restrict σ) ∂ν.toMeasure) = _
  rw [← integral_map hr.aemeasurable hF.aestronglyMeasurable, marginal_eq_withDensity h,
    integral_withDensity_eq_integral_toReal_smul
      (windowDensity N Λ (β,ν)).continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with η
  rw [ENNReal.toReal_ofReal (windowDensity_nonneg β ν η), smul_eq_mul, mul_comm]

variable {μ : ProbabilityMeasure (SpinConfiguration N)} {t : ℝ}

/-- Uniform comparison of fixed-window Borel averages by the sup distance of
the two densities. The bound is independent of the particular test. -/
theorem norm_integral_window_sub_le (hμ : ResamplesWindow t Λ μ) (hν : ResamplesWindow β Λ ν)
    {F : Pattern N Λ → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ η, ‖F η‖ ≤ C) :
    ‖(∫ σ, F (fun i => σ i.val) ∂μ.toMeasure) -
      (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure)‖ ≤
      C * ‖windowDensity N Λ (t,μ) - windowDensity N Λ (β,ν)‖ := by
  have hi (D : C(Pattern N Λ, ℝ)) :
      Integrable (fun η => F η * D η) (reference N Λ) :=
    (D.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul
      hF.aestronglyMeasurable (Eventually.of_forall hb)
  rw [integral_window hμ hF, integral_window hν hF, ← integral_sub (hi _) (hi _)]
  let d := windowDensity N Λ (t,μ) - windowDensity N Λ (β,ν)
  refine (norm_integral_le_of_norm_le_const (C := C * ‖d‖) ?_).trans_eq (by simp [d])
  filter_upwards with η
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hb η) (d.norm_coe_le_norm η) (norm_nonneg _)
    ((norm_nonneg _).trans (hb η))

variable {ι : Type*} {l : Filter ι} {u : ι → ProbabilityMeasure (SpinConfiguration N)}
  {a : ι → ℝ}

/-- Weak convergence promotes to total variation on a fixed window as soon
as the prelimit and limit laws obey its resampling identities. -/
theorem eventually_forall_window (ha : Tendsto a l (𝓝 β)) (hu : Tendsto u l (𝓝 ν))
    (h : ∀ᶠ i in l, ResamplesWindow (a i) Λ (u i)) (hν : ResamplesWindow β Λ ν)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (F : Pattern N Λ → ℝ), Measurable F → (∀ η, ‖F η‖ ≤ C) →
      ‖(∫ σ, F (fun k => σ k.val) ∂(u i).toMeasure) -
        (∫ σ, F (fun k => σ k.val) ∂ν.toMeasure)‖ < ε := by
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp
    (((windowDensity N Λ).continuous.tendsto (β,ν)).comp (ha.prodMk_nhds hu))
  have ht := hd.const_mul C
  rw [mul_zero] at ht
  filter_upwards [h, ht.eventually (gt_mem_nhds hε)] with i hi hi' F hF hb
  exact lt_of_le_of_lt (norm_integral_window_sub_le hi hν hF hb) hi'

/-- The density is strictly positive even if the exterior law is singular. -/
theorem windowDensity_pos (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (η : Pattern N Λ) : 0 < windowDensity N Λ (β,ν) η := by
  let g (σ : SpinConfiguration N) := conditionalDensity β Λ σ η
  have hg : Continuous g := (continuous_conditionalDensity N Λ).comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hs : Function.support g = Set.univ := Set.eq_univ_of_forall
    fun σ => (conditionalDensity_pos β Λ σ η).ne'
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun σ => (conditionalDensity_pos β Λ σ η).le)
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [hs, measure_univ]
  exact zero_lt_one

theorem marginal_equivalent_reference (h : ResamplesWindow β Λ ν) :
    ν.toMeasure.map (Λ.restrict (π := fun _ => Spin N)) ≪ reference N Λ ∧
      reference N Λ ≪ ν.toMeasure.map (Λ.restrict (π := fun _ => Spin N)) := by
  rw [marginal_eq_withDensity h]
  exact ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    (windowDensity N Λ (β,ν)).continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun η => (ENNReal.ofReal_pos.mpr (windowDensity_pos β ν η)).ne')⟩

variable {Ω : ι → Finset Site} {b : ι → Site → SpinSpace N} {σ : ι → SpinConfiguration N}

/-- No boundary regularity or symmetry is needed for local total variation
convergence along a weakly convergent exhaustion. -/
theorem eventually_forall_volume_window [l.NeBot] (ha : Tendsto a l (𝓝 β))
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (hu : Tendsto (fun i => volumeLaw (a i) (Ω i) (b i) (σ i)) l (𝓝 ν))
    (Λ : Finset Site) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ F : Pattern N Λ → ℝ, Measurable F → (∀ η, ‖F η‖ ≤ C) →
      ‖(∫ τ, F (fun k => τ k.val) ∂(volumeLaw (a i) (Ω i) (b i) (σ i)).toMeasure) -
        (∫ τ, F (fun k => τ k.val) ∂ν.toMeasure)‖ < ε := by
  apply eventually_forall_window ha hu _
    (resamplesWindow_of_gibbs (gibbs_of_volume_tendsto ha hΩ hu) Λ) C hε
  filter_upwards [hΩ (neighborhood Λ)] with i hi F
  exact integral_resample_of_interior _ hi _ _ (observe F)

theorem tendsto_volume_window [l.NeBot] (ha : Tendsto a l (𝓝 β))
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (hu : Tendsto (fun i => volumeLaw (a i) (Ω i) (b i) (σ i)) l (𝓝 ν))
    {F : Pattern N Λ → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ η, ‖F η‖ ≤ C) :
    Tendsto (fun i =>
      ∫ τ, F (fun k => τ k.val) ∂(volumeLaw (a i) (Ω i) (b i) (σ i)).toMeasure)
      l (𝓝 (∫ τ, F (fun k => τ k.val) ∂ν.toMeasure)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_eq_norm]
  exact (eventually_forall_volume_window ha hΩ hu Λ C hε).mono fun _ hi => hi F hF hb


end QFTModel.ONModel3D.StatisticalMechanics
end
