module

public import ONModel3D.StatisticalMechanics.FiniteVolume
public import Mathlib.Logic.Function.DependsOn
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Equality of continuous observations on arbitrary sets of sites, with
extensions by a single site and by a directed exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {μ ν : Measure (SpinConfiguration N)}
  {U V : Set Site} {x : Site}

def AgreesOn (μ ν : Measure (SpinConfiguration N)) (U : Set Site) : Prop :=
  ∀ F : C(SpinConfiguration N,ℝ), DependsOn F U → (∫ σ, F σ ∂μ) = ∫ σ, F σ ∂ν

theorem AgreesOn.mono (h : AgreesOn μ ν U) (hs : V ⊆ U) : AgreesOn μ ν V :=
  fun F hf => h F (hf.mono hs)

theorem AgreesOn.observe_eq (h : AgreesOn μ ν U) (S : Finset Site) (hS : (S : Set Site) ⊆ U)
    (F : C(Pattern N S,ℝ)) : (∫ σ, observe F σ ∂μ) = ∫ σ, observe F σ ∂ν := by
  apply h
  intro σ τ he
  exact congrArg F (funext fun i => he i.val (hS i.property))

/-- Project to `U` by keeping a fixed configuration elsewhere. -/
def keep (U : Set Site) (τ : SpinConfiguration N) : C(SpinConfiguration N,SpinConfiguration N) := by
  classical
  refine ⟨fun σ x => if x ∈ U then σ x else τ x,continuous_pi fun x => ?_⟩
  by_cases hx : x ∈ U
  · simp only [ite_eq_left hx]
    exact continuous_apply x
  · simp only [ite_eq_right hx]
    exact continuous_const

theorem keep_mem (τ σ : SpinConfiguration N) (h : x ∈ U) : keep U τ σ x = σ x := by
  classical
  simp [keep,h]

theorem dependsOn_keep (U : Set Site) (τ : SpinConfiguration N) : DependsOn (keep U τ) U := by
  classical
  intro σ ρ he
  funext x
  by_cases hx : x ∈ U
  · rw [keep_mem _ _ hx,keep_mem _ _ hx,he x hx]
  · simp [keep,hx]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem agreesOn_iff_observe :
    AgreesOn μ ν U ↔ ∀ S : Finset Site, (S : Set Site) ⊆ U → ∀ F : C(Pattern N S,ℝ),
      (∫ σ, observe F σ ∂μ) = ∫ σ, observe F σ ∂ν := by
  classical
  refine ⟨fun h => h.observe_eq,?_⟩
  intro h F hf
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  let W (r : ℕ) := (box r).filter (· ∈ U)
  let G (r : ℕ) : C(Pattern N (W r),ℝ) :=
    ⟨fun η => F (fillRegion (W r) τ η),F.continuous.comp (continuous_fill _ _)⟩
  have he (r) : (∫ σ, observe (G r) σ ∂μ) = ∫ σ, observe (G r) σ ∂ν :=
    h _ (fun _ hi => (Finset.mem_filter.mp hi).2) _
  have ht (ρ : Measure (SpinConfiguration N)) [IsFiniteMeasure ρ] :
      Tendsto (fun r => ∫ σ, observe (G r) σ ∂ρ) atTop (𝓝 (∫ σ, F σ ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun r => (observe (G r)).continuous.aestronglyMeasurable) (integrable_const _)
      (fun r => Eventually.of_forall fun σ => F.norm_coe_le_norm _)
    filter_upwards with σ
    have hl : Tendsto (fun r => fillRegion (W r) τ (fun i => σ i.val)) atTop
        (𝓝 (keep U τ σ)) := by
      apply tendsto_pi_nhds.mpr
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_subset_box {x}] with r hr
      have hx := hr (Finset.mem_singleton_self x)
      by_cases hu : x ∈ U <;> simp [fillRegion,W,hx,hu,keep]
    rw [← hf (x := keep U τ σ) (y := σ) (fun _ hx => keep_mem τ σ hx)]
    exact (F.continuous.tendsto _).comp hl
  exact tendsto_nhds_unique ((ht μ).congr' (Eventually.of_forall he)) (ht ν)

theorem agreesOn_of_exhaustion {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → Set Site}
    (h : ∀ i, AgreesOn μ ν (T i)) (ht : ∀ x ∈ U, ∀ᶠ i in l, x ∈ T i) :
    AgreesOn μ ν U := by
  apply agreesOn_iff_observe.mpr
  intro S hS F
  obtain ⟨i,hi⟩ := ((eventually_all_finset S).mpr fun x hx => ht x (hS hx)).exists
  exact (h i).observe_eq S (fun x hx => hi x hx) F

theorem AgreesOn.eq (h : AgreesOn μ ν Set.univ) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  exact h F.toContinuousMap (dependsOn_univ _)
/-- Products of an old-region test with a test at one extra site suffice
to determine the enlarged marginal. -/
theorem agreesOn_insert_of_products
    (h : ∀ G : C(SpinConfiguration N,ℝ), DependsOn G U → ∀ f : C(Spin N,ℝ),
      (∫ σ, G σ * f (σ x) ∂μ) = ∫ σ, G σ * f (σ x) ∂ν) :
    AgreesOn μ ν (insert x U) := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  let p : SpinConfiguration N → SpinConfiguration N × Spin N := fun σ => (keep U τ σ,σ x)
  have hp : Continuous p := (keep U τ).continuous.prodMk (continuous_apply x)
  have he : μ.map p = ν.map p := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro G f
    have hc : Continuous fun q : SpinConfiguration N × Spin N => G q.1 * f q.2 :=
      (G.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
    rw [integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
    exact h (G.toContinuousMap.comp (keep U τ))
      (fun _ _ hi => congrArg G (dependsOn_keep U τ hi)) f.toContinuousMap
  intro F hf
  let H := fun q : SpinConfiguration N × Spin N => F (Function.update q.1 x q.2)
  have hc : Continuous H := F.continuous.comp (continuous_update x)
  have hh (σ : SpinConfiguration N) : H (p σ) = F σ := by
    apply hf
    intro i hi
    rcases hi with rfl | hi
    · exact Function.update_self _ _ _
    by_cases hix : i = x
    · subst i
      exact Function.update_self _ _ _
    exact (Function.update_of_ne hix _ _).trans (keep_mem τ σ hi)
  have hh' := congrArg (fun ρ => ∫ q, H q ∂ρ) he
  rw [integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable] at hh'
  simpa only [hh] using hh'

/-- An unnormalized change of measure by a continuous weight. -/
def reweight (μ : Measure (SpinConfiguration N)) (w : C(SpinConfiguration N,ℝ)) :
    Measure (SpinConfiguration N) :=
  μ.withDensity fun σ => ENNReal.ofReal (w σ)

instance (w : C(SpinConfiguration N,ℝ)) : IsFiniteMeasure (reweight μ w) := by
  have hi : Integrable w μ := w.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono ?_) hi.hasFiniteIntegral
  intro σ
  exact (ENNReal.ofReal_le_ofReal (Real.le_norm_self (w σ))).trans_eq (ofReal_norm _)

omit [IsFiniteMeasure μ] in
theorem integral_reweight {w : C(SpinConfiguration N,ℝ)} (hw : ∀ σ, 0 ≤ w σ)
    (F : SpinConfiguration N → ℝ) :
    (∫ σ, F σ ∂reweight μ w) = ∫ σ, F σ * w σ ∂μ := by
  rw [reweight,integral_withDensity_eq_integral_toReal_smul
    w.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with σ
  rw [ENNReal.toReal_ofReal (hw σ), smul_eq_mul, mul_comm]


end QFTModel.ONModel3D.StatisticalMechanics
end
