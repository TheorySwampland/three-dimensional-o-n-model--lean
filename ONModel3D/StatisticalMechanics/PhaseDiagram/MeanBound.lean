module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Conditioning
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Relate lower bounds on spatial averages to the magnetization used in
the question. Conditioning on neighborhoods of an invariant mean keeps
both stationarity and the Gibbs property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {g : SpinConfiguration N → SpinSpace N} {F : ℕ → C(SpinConfiguration N, SpinSpace N)}

/-- Every value in the support of the invariant mean is approximated by
actual stationary Gibbs magnetizations. -/
theorem approximate_invariant_mean (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : Measurable g) (hf : ∀ n, F n ∈ meanTests N)
    (hi : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ)
    (hl : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => F n σ) atTop (𝓝 (g σ)))
    {v : SpinSpace N} (hv : v ∈ (ν.toMeasure.map g).support) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant μ ∧
      IsGibbsState β μ ∧ ‖magnetization μ - v‖ ≤ ε := by
  let E := g ⁻¹' Metric.ball v ε
  have he : MeasurableSet E := hm measurableSet_ball
  have hp : ν.toMeasure E ≠ 0 := by
    have h := (Measure.mem_support_iff_forall v).mp hv _ (Metric.ball_mem_nhds v hε)
    rw [Measure.map_apply hm measurableSet_ball] at h
    exact h.ne'
  have hinv (a : Site) : ∀ᵐ σ ∂ν.toMeasure, shift a σ ∈ E ↔ σ ∈ E := by
    filter_upwards [hi a] with σ hs
    simp only [E,Set.mem_preimage,hs]
  let μ := condition ν E hp
  have hμ := condition_stationary ht he hinv hp
  refine ⟨μ,hμ,condition_gibbs ht hg he hinv hp,?_⟩
  have hac : μ.toMeasure ≪ ν.toMeasure := cond_absolutelyContinuous
  have hl' := hl.filter_mono hac.ae_le
  have hb : ∀ᵐ σ ∂μ.toMeasure, ‖g σ‖ ≤ 1 := hl'.mono fun σ h =>
    le_of_tendsto h.norm (Eventually.of_forall fun n => (hf n).1 σ)
  have hlim : Tendsto (fun n => ∫ σ, F n σ ∂μ.toMeasure) atTop
      (𝓝 (∫ σ, g σ ∂μ.toMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (F n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hf n).1) hl'
  have hmean : magnetization μ = ∫ σ, g σ ∂μ.toMeasure :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hf n).2 μ hμ).symm)) hlim
  have hnear : ∀ᵐ σ ∂μ.toMeasure, ‖g σ - v‖ ≤ ε := by
    have hmem : ∀ᵐ σ ∂μ.toMeasure, σ ∈ E := ae_cond_mem he
    filter_upwards [hmem] with σ hσ
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hσ).le
  have hbound := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (f := fun σ => g σ - v) hnear
  rw [integral_sub (Integrable.of_bound hm.aestronglyMeasurable 1 hb)
    (integrable_const _),← hmean,integral_const,probReal_univ,one_smul,mul_one] at hbound
  exact hbound

theorem ae_norm_invariant_mean_le (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : Measurable g) (hf : ∀ n, F n ∈ meanTests N)
    (hi : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ)
    (hl : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => F n σ) atTop (𝓝 (g σ))) :
    ∀ᵐ σ ∂ν.toMeasure, ‖g σ‖ ≤ spontaneousMagnetization N β := by
  have hae : ∀ᵐ v ∂ν.toMeasure.map g, v ∈ (ν.toMeasure.map g).support :=
    Measure.support_mem_ae
  refine ae_of_ae_map (μ := ν.toMeasure) (p := fun v => ‖v‖ ≤ spontaneousMagnetization N β)
    hm.aemeasurable (hae.mono ?_)
  intro v hv
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨μ,hμ,gμ,he⟩ := approximate_invariant_mean ht hg hm hf hi hl hv hε
  exact (norm_le_norm_add_norm_sub (magnetization μ) v).trans
    (add_le_add (norm_magnetization_le hμ gμ) he)
/-- A lower bound on the second moments of all stationary mean tests
survives the mean ergodic limit and forces the thermodynamic order parameter. -/
theorem sq_spontaneousMagnetization_ge (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    {c : ℝ} (hb : ∀ H ∈ meanTests N, c ≤ ∫ σ, ‖H σ‖ ^ 2 ∂ν.toMeasure) :
    c ≤ spontaneousMagnetization N β ^ 2 := by
  obtain ⟨g,F,hm,hf,hi,hl⟩ := exists_invariant_mean ht
  have ha := ae_norm_invariant_mean_le ht hg hm hf hi hl
  have hlim : Tendsto (fun n => ∫ σ, ‖F n σ‖ ^ 2 ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, ‖g σ‖ ^ 2 ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((F n).continuous.norm.pow 2).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with σ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) ((hf n).1 σ)
    · exact hl.mono fun _ h => h.norm.pow 2
  refine (ge_of_tendsto hlim (Eventually.of_forall fun n => hb _ (hf n))).trans ?_
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := spontaneousMagnetization N β ^ 2) ?_).trans_eq
    (by simp)
  filter_upwards [ha] with σ hσ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hσ _

/-- A common second-moment lower bound on approximating laws needs to
hold only eventually for each fixed continuous mean test. -/
theorem sq_spontaneousMagnetization_ge_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ProbabilityMeasure (SpinConfiguration N)}
    (hu : Tendsto u l (𝓝 ν)) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    {c : ℝ} (hb : ∀ H ∈ meanTests N, ∀ᶠ i in l, c ≤ ∫ σ, ‖H σ‖ ^ 2 ∂(u i).toMeasure) :
    c ≤ spontaneousMagnetization N β ^ 2 := by
  apply sq_spontaneousMagnetization_ge ht hg
  intro H hh
  let G : C(SpinConfiguration N,ℝ) := ⟨_,H.continuous.norm.pow 2⟩
  exact ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto _).comp hu)
    (hb H hh)

/-- In fact the support values themselves occur as stationary magnetizations. -/
theorem realizes_invariant_mean (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : Measurable g) (hf : ∀ n, F n ∈ meanTests N)
    (hi : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ)
    (hl : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => F n σ) atTop (𝓝 (g σ)))
    {v : SpinSpace N} (hv : v ∈ (ν.toMeasure.map g).support) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant μ ∧
      IsGibbsState β μ ∧ magnetization μ = v := by
  let K := {μ : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant μ ∧ IsGibbsState β μ}
  have hc : IsClosed (magnetization '' K) :=
    ((isCompact_stationary_gibbs N β).image (continuous_magnetization N)).isClosed
  have he : v ∈ closure (magnetization '' K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨μ,hμ,gμ,hv'⟩ := approximate_invariant_mean ht hg hm hf hi hl hv (half_pos hε)
    exact ⟨_,⟨μ,⟨hμ,gμ⟩,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact hv'.trans_lt (half_lt_self hε)⟩
  rw [hc.closure_eq] at he
  obtain ⟨μ,⟨hμ,gμ⟩,hv'⟩ := he
  exact ⟨μ,hμ,gμ,hv'⟩


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
