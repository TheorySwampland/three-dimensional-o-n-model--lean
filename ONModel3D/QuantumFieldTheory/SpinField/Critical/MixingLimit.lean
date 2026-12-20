module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection

/-! Pass the uniform maximal-correlation estimate to a weak limit
before taking large translations. For the tail argument, the two
observables may belong to the full real L² space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (covariance_sq_le IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → ProbabilityMeasure (SpinConfiguration N)}
  {S T : Finset Site} {X Y : SpinConfiguration N → ℝ}

theorem lagCovariance_of_reflected_limit (hu : Tendsto u l (𝓝 ν))
    (hp : ∀ᶠ k in l, IsReflectionPositiveState (u k).toMeasure)
    (F : C(Pattern N S,ℝ)) (G : C(Pattern N T,ℝ)) :
    Tendsto (lagCovariance ν (observe F) (observe G)) cofinite (𝓝 0) := by
  obtain ⟨r,hr⟩ := exists_support_radius S
  obtain ⟨s,hs⟩ := exists_support_radius T
  have hd : Tendsto (dist (0 : Site)) cofinite atTop := by
    rw [← cocompact_eq_cofinite]
    exact tendsto_dist_left_cocompact_atTop _
  let C := 300 * Real.sqrt ((1+(r:ℝ)) * (1+(s:ℝ)))
  have hb := (hd.const_div_atTop C).mul_const (‖F‖ * ‖G‖)
  rw [zero_mul] at hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hd.eventually (eventually_ge_atTop (4 * (1 + max (r : ℝ) (s : ℝ)))),
    hb.eventually (gt_mem_nhds hε)] with a ha he
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt ?_ he
  refine le_of_tendsto (((continuous_lagCovariance (observe F) (observe G) a).abs.tendsto ν).comp hu)
    (hp.mono fun k hk => ?_)
  exact cylinder_correlation_bound hk F G a hr hs ha

private theorem cylinder_error (hX : MemLp X 2 ν.toMeasure)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ (S : Finset Site) (F : C(Pattern N S,ℝ)),
      variance (X - ⇑(observe F)) ν.toMeasure * K ≤ ε^2 := by
  have hp : 0 < K+1 := by positivity
  obtain ⟨S,F,hF⟩ := exists_cylinder_L2 hX (div_pos (pow_pos hε 2) hp)
  refine ⟨S,F,?_⟩
  have hv := variance_le_expectation_sq
    (hX.aestronglyMeasurable.sub (observe F).continuous.aestronglyMeasurable)
  have hh : variance (X - ⇑(observe F)) ν.toMeasure < ε^2 / (K+1) := hv.trans_lt hF
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (variance_nonneg _ _)).trans ((lt_div_iff₀ hp).mp hh).le

private theorem variance_sub_shift (ht : IsTranslationInvariant ν) (a : Site)
    (hX : MemLp X 2 ν.toMeasure) (hY : MemLp Y 2 ν.toMeasure) :
    variance (X ∘ shift a - Y ∘ shift a) ν.toMeasure = variance (X-Y) ν.toMeasure := by
  have hs : MeasurePreserving (shift a) ν.toMeasure ν.toMeasure := ht a
  rw [show X ∘ shift a - Y ∘ shift a = (fun σ => (X-Y) (shift a σ)) from rfl]
  exact hs.variance_fun_comp (f := X-Y) (hX.sub hY).aemeasurable

private theorem error_by_thirds {x y z ε : ℝ}
    (h₁ : |x-y| ≤ ε/3) (h₂ : |y-z| ≤ ε/3) (h₃ : |z| < ε/3) : |x| < ε := by
  rw [abs_le] at h₁ h₂
  rw [abs_lt] at h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

/-- Extension of the cylinder conclusion as in PhaseDiagram.StrongMixing.
Here the input giving the cylinder limit is uniform in the approximating state. -/
theorem covariance_of_reflected_limit (hu : Tendsto u l (𝓝 ν))
    (hp : ∀ᶠ k in l, IsReflectionPositiveState (u k).toMeasure)
    (hX : MemLp X 2 ν.toMeasure) (hY : MemLp Y 2 ν.toMeasure) :
    Tendsto (fun a : Site => covariance X (Y ∘ shift a) ν.toMeasure) cofinite (𝓝 0) := by
  have ht : IsTranslationInvariant ν :=
    (isClosed_translationInvariant N).mem_of_tendsto hu (hp.mono fun _ h => h.stationary)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < ε/3 := by positivity
  obtain ⟨S,F,hF⟩ := cylinder_error hX (variance_nonneg Y ν.toMeasure) hd
  have hf : MemLp (observe F) 2 ν.toMeasure :=
    (observe F).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨T,G,hG⟩ := cylinder_error hY (variance_nonneg (observe F) ν.toMeasure) hd
  have hg : MemLp (observe G) 2 ν.toMeasure :=
    (observe G).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hl := lagCovariance_of_reflected_limit hu hp F G
  filter_upwards [Metric.tendsto_nhds.mp hl _ hd] with a ha
  have ht' : MeasurePreserving (shift a) ν.toMeasure ν.toMeasure := ht a
  have hY' := hY.comp_measurePreserving ht'
  have hg' := hg.comp_measurePreserving ht'
  have h₁ : |covariance X (Y ∘ shift a) ν.toMeasure -
      covariance (observe F) (Y ∘ shift a) ν.toMeasure| ≤ ε/3 := by
    rw [← covariance_sub_left hX hf hY']
    apply le_of_sq_le_sq _ hd.le
    rw [sq_abs]
    refine (covariance_sq_le (hX.sub hf) hY').trans ?_
    rw [show variance (Y ∘ shift a) ν.toMeasure = variance Y ν.toMeasure from
      ht'.variance_fun_comp hY.aemeasurable]
    exact hF
  have h₂ : |covariance (observe F) (Y ∘ shift a) ν.toMeasure -
      covariance (observe F) (observe G ∘ shift a) ν.toMeasure| ≤ ε/3 := by
    rw [← covariance_sub_right hf hY' hg']
    apply le_of_sq_le_sq _ hd.le
    rw [sq_abs]
    refine (covariance_sq_le hf (hY'.sub hg')).trans ?_
    rw [variance_sub_shift ht a hY hg,mul_comm]
    exact hG
  have h₃ : |covariance (observe F) (observe G ∘ shift a) ν.toMeasure| < ε/3 := by
    rw [covariance_eq_sub hf hg']
    rw [Real.dist_eq,sub_zero] at ha
    exact ha
  rw [Real.dist_eq,sub_zero]
  exact error_by_thirds h₁ h₂ h₃

open QFTInfra.LatticeMaximalCorrelation (ReflectionPositive tendsto_nsmul_cofinite)

theorem reflectionPositiveState_of_tendsto (hu : Tendsto u l (𝓝 ν))
    (hp : ∀ᶠ k in l, IsReflectionPositiveState (u k).toMeasure) :
    IsReflectionPositiveState ν.toMeasure := by
  have ht : IsTranslationInvariant ν :=
    (isClosed_translationInvariant N).mem_of_tendsto hu (hp.mono fun _ h => h.stationary)
  have hc := cubic_of_tendsto hu (hp.mono fun _ h => h.cubic)
  have pass (H : Set Site) (θ : Site → Site)
      (hθ : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ θ) ν.toMeasure ν.toMeasure)
      (hr : ∀ᶠ k in l, ReflectionPositive (u k).toMeasure H θ) :
      ReflectionPositive ν.toMeasure H θ := by
    refine ContinuousReflection.reflectionPositive (continuousReflection_of_tendsto hu ?_) hθ
    intro A hA hH F hF hd
    exact hr.mono fun _ h => h A hA hH F
      ⟨hF.measurable,hF.memLp_of_hasCompactSupport (.of_compactSpace _),hd⟩
  exact ⟨ht,fun _ _ _ _ _ _ hF hG =>
      covariance_of_reflected_limit hu hp hF.memLp hG.memLp,hc,
    fun i k => pass _ _ (hc.axis ht i k) (hp.mono fun _ h => h.axis i k),
    fun i j hij ε hε k => pass _ _ (hc.diagonal ht i j hij ε hε k)
      (hp.mono fun _ h => h.diagonal i j hij ε hε k)⟩

/-- This also applies to a tail conditional expectation, with no
locality restriction. In particular one can take two axial steps. -/
theorem ae_constant_of_reflected_limit (hu : Tendsto u l (𝓝 ν))
    (hp : ∀ᶠ k in l, IsReflectionPositiveState (u k).toMeasure)
    {a : Site} (ha : a ≠ 0) (hX : MemLp X 2 ν.toMeasure)
    (hinv : X ∘ shift a =ᵐ[ν.toMeasure] X) :
    ∀ᵐ σ ∂ν.toMeasure, X σ = ∫ τ, X τ ∂ν.toMeasure := by
  have ht : IsTranslationInvariant ν :=
    (isClosed_translationInvariant N).mem_of_tendsto hu (hp.mono fun _ h => h.stationary)
  have hn (n : ℕ) : X ∘ shift (n • a) =ᵐ[ν.toMeasure] X := by
    induction n with
    | zero =>
      rw [zero_smul, show shift (N := N) 0 = id by funext σ x; simp [shift]]
      exact EventuallyEq.rfl
    | succ n ih =>
      rw [succ_nsmul, show shift (N := N) (n • a + a) = shift a ∘ shift (n • a) by
        funext σ x; simp [shift,add_assoc]]
      exact (hinv.comp_tendsto (ht (n • a)).quasiMeasurePreserving.tendsto_ae).trans ih
  have hl := (covariance_of_reflected_limit hu hp hX hX).comp (tendsto_nsmul_cofinite ha)
  apply ae_eq_integral_of_variance_eq_zero hX
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr' (Eventually.of_forall fun n => ?_))
  change covariance X (X ∘ shift (n • a)) ν.toMeasure = variance X ν.toMeasure
  have hx : MemLp (X ∘ shift (n • a)) 2 ν.toMeasure :=
    hX.comp_measurePreserving (ht (n • a))
  have he : X * (X ∘ shift (n • a)) =ᵐ[ν.toMeasure] X * X :=
    EventuallyEq.rfl.mul (hn n)
  rw [← covariance_self hX.aemeasurable,covariance_eq_sub hX hx,covariance_eq_sub hX hX,
    integral_congr_ae (hn n),integral_congr_ae he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
