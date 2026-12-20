module

public import ONModel3D.StatisticalMechanics.Window
public import ONModel3D.StatisticalMechanics.Specification
public import ONModel3D.StatisticalMechanics.Reduction
import Mathlib.Topology.Ultrafilter

/-! A fixed bounded Borel window test has the same expectation in every Gibbs
state exactly when the oscillation over deterministic boundaries vanishes.
No symmetry hypothesis on any of the laws is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {S : Finset Site} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Pattern N S → ℝ} {C : ℝ}

def windowMean (F : Pattern N S → ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  ∫ σ, F (fun i => σ i.val) ∂ν.toMeasure

theorem integrable_windowTest (hF : Measurable F) (hb : ∀ η, ‖F η‖ ≤ C)
    (ν : ProbabilityMeasure (SpinConfiguration N)) :
    Integrable (fun σ => F (fun i => σ i.val)) ν.toMeasure := by
  have hr : Measurable (S.restrict (π := fun _ => Spin N)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact Integrable.of_bound (hF.comp hr).aestronglyMeasurable C
    (Eventually.of_forall fun σ => hb (S.restrict σ))

/-- Agreement on a single test forces convergence of that test for every
exhaustion, even without uniqueness for the other observables. -/
theorem tendsto_windowMean_of_common {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {Ω : ι → Finset Site} (ha : Tendsto a l (𝓝 β))
    (hΩ : ∀ T : Finset Site, ∀ᶠ i in l, T ⊆ Ω i)
    (b : ι → Site → SpinSpace N) (σ : ι → SpinConfiguration N)
    (hF : Measurable F) (hb : ∀ η, ‖F η‖ ≤ C) {c : ℝ}
    (h : ∀ μ, IsGibbsState β μ → windowMean F μ = c) :
    Tendsto (fun i => windowMean F (volumeLaw (a i) (Ω i) (b i) (σ i))) l (𝓝 c) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u i := volumeLaw (a i) (Ω i) (b i) (σ i)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  have ht := ha.mono_left hU
  have he (T) := (hΩ T).filter_mono hU
  rw [← h _ (gibbs_of_volume_tendsto ht he hu)]
  exact tendsto_volume_window ht he hu hF hb

/-- Pointwise in the fixed test, uniform in the pair of exterior configurations. -/
def VanishingBoundaryOscillation (β : ℝ) (F : Pattern N S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ σ τ : SpinConfiguration N,
    ‖windowMean F (updateLaw β (box r) σ) - windowMean F (updateLaw β (box r) τ)‖ < ε

theorem common_mean_iff_oscillation (hν : IsGibbsState β ν)
    (hF : Measurable F) (hb : ∀ η, ‖F η‖ ≤ C) :
    (∀ μ, IsGibbsState β μ → windowMean F μ = windowMean F ν) ↔
      VanishingBoundaryOscillation β F := by
  constructor
  · intro h ε hε
    let r : ℕ × SpinConfiguration N × SpinConfiguration N → ℕ := Prod.fst
    let l := comap r atTop
    have hΩ (T : Finset Site) : ∀ᶠ i in l, T ⊆ box (r i) :=
      tendsto_comap.eventually (eventually_subset_box T)
    have ht (σ : ℕ × SpinConfiguration N × SpinConfiguration N → SpinConfiguration N) :
        Tendsto (fun i => windowMean F (updateLaw β (box (r i)) (σ i))) l (𝓝 (windowMean F ν)) :=
      tendsto_windowMean_of_common tendsto_const_nhds hΩ (fun i x => (σ i x).val) σ hF hb h
    have hd := ((ht (fun i => i.2.1)).sub (ht (fun i => i.2.2))).norm
    rw [sub_self, norm_zero] at hd
    filter_upwards [eventually_comap.mp (hd.eventually (gt_mem_nhds hε))] with k hk σ τ
    exact hk (k,σ,τ) rfl
  · intro h μ hμ
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r,hr⟩ := (h ε hε).exists
    rw [zero_add]
    exact norm_sub_le_of_update hμ hν (box r) (integrable_windowTest hF hb μ)
      (integrable_windowTest hF hb ν) (fun σ τ => (hr σ τ).le)
/-- The same centered free cubes as in the question, allowing a Borel
function on a fixed window. -/
def freeWindowMean (β : ℝ) (r : ℕ) (F : Pattern N S → ℝ) : ℝ :=
  if h : S ⊆ box r then
    finiteExpectation (N := N) β (box r) 0 fun η => F (fun i => η ⟨i.val, h i.property⟩)
  else 0

theorem freeWindowMean_continuous (β : ℝ) (r : ℕ) (F : C(Pattern N S, ℝ)) :
    freeWindowMean β r F = freeExpectation β r S F := rfl

theorem eventually_freeWindowMean (β : ℝ) (σ : ℕ → SpinConfiguration N) (hF : Measurable F) :
    (fun r => windowMean F (volumeLaw β (box r) 0 (σ r))) =ᶠ[atTop]
      (fun r => freeWindowMean β r F) := by
  have hr : Measurable (S.restrict (π := fun _ => Spin N)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hf : Measurable (fun τ : SpinConfiguration N =>
    F (S.restrict (π := fun _ => Spin N) τ)) := hF.comp hr
  filter_upwards [eventually_subset_box S] with r hs
  change (∫ τ, F (S.restrict τ) ∂(volumeLaw β (box r) 0 (σ r)).toMeasure) = _
  rw [volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill _ _).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_patternLaw, freeWindowMean, dite_eq_left hs]
  apply congrArg (finiteExpectation (N := N) β (box r) 0)
  funext η
  change F (fun i => fillRegion (box r) (σ r) η i.val) = _
  simp only [fillRegion, dite_eq_left (hs (Subtype.property _))]

theorem tendsto_freeWindowMean (h : IsFreeBoundaryState β ν)
    (hF : Measurable F) (hb : ∀ η, ‖F η‖ ≤ C) :
    Tendsto (fun r => freeWindowMean β r F) atTop (𝓝 (windowMean F ν)) := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  have ht := (isFreeBoundaryState_iff_tendsto β ν (fun _ _ => s)).mp h
  exact (tendsto_volume_window tendsto_const_nhds eventually_subset_box ht hF hb).congr'
    (eventually_freeWindowMean β (fun _ _ => s) hF)

/-- A single convergent bounded Borel test identifies its expectation in
every cluster point, with the observation fixed at the original sites. -/
theorem windowMean_of_free_cluster {σ : ℕ → SpinConfiguration N}
    (h : MapClusterPt ν atTop (fun r => volumeLaw β (box r) 0 (σ r)))
    (hF : Measurable F) (hb : ∀ η, ‖F η‖ ≤ C) {c : ℝ}
    (ht : Tendsto (fun r => freeWindowMean β r F) atTop (𝓝 c)) : windowMean F ν = c := by
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp h
  have hΩ (T) := (eventually_subset_box T).filter_mono hU
  exact tendsto_nhds_unique (tendsto_volume_window tendsto_const_nhds hΩ hu hF hb)
    ((ht.mono_left hU).congr' ((eventually_freeWindowMean β σ hF).symm.filter_mono hU))

variable {W : ∀ S : Finset Site, (Pattern N S → ℝ) → Prop}

/-- A separating family need only recognize one reference law among the
Gibbs states. It need not distinguish other pairs of probability measures. -/
def RecognizesGibbs (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (W : ∀ S : Finset Site, (Pattern N S → ℝ) → Prop) : Prop :=
  ∀ μ, IsGibbsState β μ → (∀ S F, W S F → windowMean F μ = windowMean F ν) → μ = ν

theorem gibbs_unique_iff_oscillation (hν : IsGibbsState β ν)
    (hw : ∀ S F, W S F → Measurable F ∧ ∃ C, ∀ η, ‖F η‖ ≤ C)
    (hid : RecognizesGibbs β ν W) :
    {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β μ}.Subsingleton ↔
      ∀ S F, W S F → VanishingBoundaryOscillation β F := by
  constructor
  · intro hu S F hf
    obtain ⟨hm,_,hb⟩ := hw S F hf
    exact (common_mean_iff_oscillation hν hm hb).mp fun _ hμ => congrArg _ (hu hμ hν)
  · intro h
    apply Set.subsingleton_of_forall_eq ν
    intro μ hμ
    apply hid μ hμ
    intro S F hf
    obtain ⟨hm,_,hb⟩ := hw S F hf
    exact (common_mean_iff_oscillation hν hm hb).mpr (h S F hf) μ hμ

theorem free_iff_windowMean (hw : ∀ S F, W S F → Measurable F ∧ ∃ C, ∀ η, ‖F η‖ ≤ C)
    (hid : RecognizesGibbs β ν W) :
    IsFreeBoundaryState β ν ↔ ∀ S F, W S F →
      Tendsto (fun r => freeWindowMean β r F) atTop (𝓝 (windowMean F ν)) := by
  constructor
  · intro h S F hf
    obtain ⟨hm,_,hb⟩ := hw S F hf
    exact tendsto_freeWindowMean h hm hb
  · intro h
    obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
    rw [isFreeBoundaryState_iff_tendsto β ν (fun _ _ => s)]
    apply tendsto_nhds_of_unique_mapClusterPt
    intro μ hμ
    apply hid μ (gibbs_of_volume_cluster tendsto_const_nhds eventually_subset_box hμ)
    intro S F hf
    obtain ⟨hm,_,hb⟩ := hw S F hf
    exact windowMean_of_free_cluster hμ hm hb (h S F hf)

/-- An unconditional deterministic-boundary formulation of the entire second
question, retaining the exact bulk threshold. -/
theorem critical_iff_boundary_oscillation (N : ℕ+) :
    (∃ ν : CriticalState N, IsTranslationInvariant ν.val ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ ↔ μ = ν.val) ↔
      ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
        VanishingBoundaryOscillation (criticalBeta N) F := by
  obtain ⟨ν,hν⟩ := exists_gibbs N (criticalBeta N)
  rw [critical_gibbs_state_iff]
  constructor
  · intro h S F
    exact (common_mean_iff_oscillation hν F.continuous.measurable F.norm_coe_le_norm).mp
      fun _ hμ => congrArg _ (h hμ hν)
  · intro h
    apply Set.subsingleton_of_forall_eq ν
    intro μ hμ
    apply ext_of_observe
    intro S F
    exact (common_mean_iff_oscillation hν F.continuous.measurable F.norm_coe_le_norm).mpr
      (h S F) μ hμ

/-- In the uniqueness regime the convergence is uniform simultaneously over
all exterior vectors, extensions and unit-bounded Borel tests on a fixed window. -/
theorem uniform_window_of_unique (h : ∀ μ, IsGibbsState β μ → μ = ν)
    (S : Finset Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ (b : Site → SpinSpace N) (σ : SpinConfiguration N)
      (F : Pattern N S → ℝ), Measurable F → (∀ η, ‖F η‖ ≤ 1) →
      ‖windowMean F (volumeLaw β (box r) b σ) - windowMean F ν‖ < ε := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let r : ℕ × (Site → SpinSpace N) × SpinConfiguration N → ℕ := Prod.fst
  let l := comap r atTop
  have : l.NeBot := comap_neBot fun T hT => by
    obtain ⟨i,hi⟩ := Filter.nonempty_of_mem hT
    exact ⟨(i,0,fun _ => s),hi⟩
  have hΩ (T : Finset Site) : ∀ᶠ i in l, T ⊆ box (r i) :=
    tendsto_comap.eventually (eventually_subset_box T)
  have ht := tendsto_volume_of_unique h tendsto_const_nhds hΩ (fun i => i.2.1) (fun i => i.2.2)
  have he := eventually_forall_volume_window tendsto_const_nhds hΩ ht S 1 hε
  filter_upwards [eventually_comap.mp he] with k hk b σ
  exact hk (k,b,σ) rfl


end QFTModel.ONModel3D.StatisticalMechanics
end
