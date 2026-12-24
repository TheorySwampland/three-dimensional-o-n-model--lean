module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
public import ONModel3D.StatisticalMechanics.Specification
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel
import Mathlib.Probability.Moments.Variance

/-! In a pure Gibbs state the conditional mean of a cylinder function given
the spins outside a large cube is close to its mean. The conditional mean reads
the exterior neighbors of the cube, and its variance is the covariance with
the original function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter MeasureTheory PhaseDiagram ProbabilityTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {Λ S : Finset Site}

theorem abs_resample_le (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) : |resample β Λ F σ| ≤ ‖F‖ := by
  rw [← integral_updateLaw, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := (updateLaw β Λ σ).toMeasure)
    (f := F) (Eventually.of_forall F.norm_coe_le_norm)

/-- The conditional mean of a function of the spins in `Λ` reads the exterior neighbors. -/
theorem dependsOn_resample (β : ℝ) (hS : S ⊆ Λ) (F : C(Pattern N S, ℝ)) :
    DependsOn (resample β Λ (observe F)) (↑(neighborhood Λ \ Λ) : Set Site) := by
  intro σ τ he
  let ξ := fillRegion Λ τ (fun i => σ i.val)
  have hn (x : Site) (hx : x ∈ neighborhood Λ) : σ x = ξ x := by
    by_cases h : x ∈ Λ
    · simp [ξ, fillRegion, h]
    · simpa only [ξ, fillRegion, dite_eq_right h] using he x (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  have hf (η : Pattern N Λ) : observe F (fillRegion Λ σ η) = observe F (fillRegion Λ ξ η) := by
    refine congrArg F (funext fun i => ?_)
    simp only [fillRegion, dite_eq_left (hS i.property)]
  refine Eq.trans (b := resample β Λ (observe F) ξ) ?_ (resample_fill β Λ (observe F) τ _)
  simp only [resample, finiteExpectation, hf, weight_eq_of_neighborhood hn]

theorem integral_resample (hg : IsGibbsState β ν) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, resample β Λ F σ ∂ν.toMeasure := by
  simpa only [integral_updateLaw] using integral_update_of_gibbs hg Λ
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The second moment of a conditional mean. -/
theorem integral_mul_resample (hg : IsGibbsState β ν) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ * resample β Λ F σ ∂ν.toMeasure) = ∫ σ, resample β Λ F σ ^ 2 ∂ν.toMeasure := by
  have h := integral_resample hg Λ (F * ⟨_, continuous_resample β Λ F⟩)
  simp only [ExternalField.resample_mul_exterior β Λ F ⟨_, continuous_resample β Λ F⟩
    (resample_fill β Λ F)] at h
  simpa only [ContinuousMap.mul_apply, ContinuousMap.coe_mk, sq] using h

theorem tendsto_sq_resample_sub (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν) {r₀ : ℕ}
    (hS : ∀ r, S ⊆ box (r + r₀)) (F : C(Pattern N S, ℝ)) :
    Tendsto (fun r => ∫ σ, (resample β (box (r + r₀)) (observe F) σ -
      ∫ τ, observe F τ ∂ν.toMeasure)^2 ∂ν.toMeasure) atTop (𝓝 0) := by
  let B := fun r => box (r + r₀)
  let A := fun r => neighborhood (B r) \ B r
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let G (r : ℕ) : C(Pattern N (A r), ℝ) :=
    ⟨fun η => resample β (B r) (observe F) (fillRegion (A r) τ η),
      (continuous_resample β (B r) (observe F)).comp (continuous_fill _ _)⟩
  have hG (r : ℕ) (σ : SpinConfiguration N) :
      observe (G r) σ = resample β (B r) (observe F) σ := by
    refine dependsOn_resample β (hS r) F fun x hx => ?_
    rw [fillRegion, dite_eq_left (show x ∈ A r from hx)]
  have hA (Λ : Finset Site) : ∀ᶠ r in atTop, Disjoint (A r) Λ := by
    filter_upwards [(tendsto_add_atTop_nat r₀).eventually (eventually_subset_box Λ)] with r hr
    exact Finset.disjoint_left.mpr fun _ ha hl => (Finset.mem_sdiff.mp ha).2 (hr hl)
  have hb (r) : ‖observe (G r)‖ ≤ ‖observe F‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun σ => by
      rw [hG, Real.norm_eq_abs]
      exact abs_resample_le β _ _ σ
  refine (tendsto_exterior_covariance hp hg (observe F) G hA _ (norm_nonneg _) hb).congr
    fun r => ?_
  have hm := integral_resample hg (B r) (observe F)
  have hL : MemLp (resample β (B r) (observe F)) 2 ν.toMeasure :=
    (continuous_resample β (B r) (observe F)).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [hm, ← variance_eq_integral hL.aemeasurable, variance_eq_sub hL]
  unfold readings
  simp only [ContinuousMap.mul_apply, hG, Pi.pow_apply]
  rw [integral_mul_resample hg, hm, sq (∫ σ, _ ∂ν.toMeasure)]

/-- Conditional means given the exterior of a large cube are close to the mean. -/
theorem exists_resample_near (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν)
    (F : C(Pattern N S, ℝ)) {ε : ℝ} (hε : 0 < ε) : ∃ r, ∫ σ, |resample β (box r) (observe F) σ -
      ∫ τ, observe F τ ∂ν.toMeasure| ∂ν.toMeasure ≤ ε := by
  obtain ⟨r₀, hr⟩ := eventually_atTop.mp (eventually_subset_box S)
  have ht := tendsto_sq_resample_sub hp hg (fun r => hr (r + r₀) (Nat.le_add_left _ _)) F
  obtain ⟨r, h⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))).exists
  refine ⟨r + r₀, ?_⟩
  let D := fun σ => |resample β (box (r + r₀)) (observe F) σ - ∫ τ, observe F τ ∂ν.toMeasure|
  have hD : Continuous D := ((continuous_resample β _ _).sub continuous_const).abs
  have hv := variance_nonneg D ν.toMeasure
  rw [variance_eq_sub (hD.memLp_of_hasCompactSupport (.of_compactSpace _))] at hv
  refine le_of_sq_le_sq ?_ hε.le
  refine (sub_nonneg.mp hv).trans (le_of_eq_of_le ?_ h.le)
  simp only [D, Pi.pow_apply, sq_abs]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end
