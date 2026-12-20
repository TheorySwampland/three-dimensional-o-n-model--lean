module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Correlation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Extend mixing from continuous cylinders to all square-integrable tests,
so the mixing field of the general lattice theorem is supplied by purity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (covariance_sq_le)
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {X Y : SpinConfiguration N → ℝ}

/-- Continuous cylinder approximation in mean square. -/
theorem exists_cylinder_L2 (hX : MemLp X 2 ν.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Site) (F : C(Pattern N S,ℝ)),
      (∫ σ, (X σ - observe F σ)^2 ∂ν.toMeasure) < ε := by
  have h : MemLp X (ENNReal.ofReal 2) ν.toMeasure := by simpa using hX
  obtain ⟨G,hG,_⟩ := h.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) (half_pos hε)
  have he : (∫ σ, (X σ - G σ)^2 ∂ν.toMeasure) < ε := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hG.trans_lt (half_lt_self hε)
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  let F (r : ℕ) : C(Pattern N (box r),ℝ) :=
    ⟨fun η => G (fillRegion (box r) τ η), G.continuous.comp (continuous_fill _ _)⟩
  have hb : MemLp (fun σ => ‖X σ‖ + ‖G‖) 2 ν.toMeasure := hX.norm.add (memLp_const _)
  have ht : Tendsto (fun r => ∫ σ, (X σ - observe (F r) σ)^2 ∂ν.toMeasure)
      atTop (𝓝 (∫ σ, (X σ - G σ)^2 ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => (‖X σ‖ + ‖G‖)^2)
      (fun r => (hX.aestronglyMeasurable.sub
        (observe (F r)).continuous.aestronglyMeasurable).pow 2)
      hb.integrable_sq (fun r => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => ?_)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add le_rfl (G.norm_coe_le_norm _))) 2
    · exact (tendsto_const_nhds.sub
        ((G.continuous.tendsto σ).comp (tendsto_truncation τ σ))).pow 2
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds he)).exists
  exact ⟨box r,F r,hr⟩

private theorem exists_cylinder_variance (hX : MemLp X 2 ν.toMeasure)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ (S : Finset Site) (F : C(Pattern N S,ℝ)),
      variance (X - ⇑(observe F)) ν.toMeasure * K ≤ ε^2 := by
  have h : 0 < K+1 := by positivity
  obtain ⟨S,F,hF⟩ := exists_cylinder_L2 hX (div_pos (pow_pos hε 2) h)
  have hv := variance_le_expectation_sq
    (hX.aestronglyMeasurable.sub (observe F).continuous.aestronglyMeasurable)
  refine ⟨S,F,?_⟩
  have hlt : variance (X - ⇑(observe F)) ν.toMeasure < ε^2 / (K+1) :=
    lt_of_le_of_lt hv hF
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (variance_nonneg _ _)).trans ((lt_div_iff₀ h).mp hlt).le

private theorem three_errors {x y z ε : ℝ}
    (h₁ : |x-y| ≤ ε/4) (h₂ : |y-z| ≤ ε/4) (h₃ : |z| < ε/4) : |x| < ε := by
  rw [abs_le] at h₁ h₂
  rw [abs_lt] at h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

private theorem variance_shift_sub (ht : IsTranslationInvariant ν) (a : Site)
    (hX : MemLp X 2 ν.toMeasure) (hY : MemLp Y 2 ν.toMeasure) :
    variance (X ∘ shift a - Y ∘ shift a) ν.toMeasure = variance (X-Y) ν.toMeasure := by
  have h : MeasurePreserving (shift a) ν.toMeasure ν.toMeasure := ht a
  rw [show (X ∘ shift a - Y ∘ shift a) = (fun σ => (X-Y) (shift a σ)) from rfl]
  exact h.variance_fun_comp (f := X-Y) (hX.sub hY).aemeasurable

theorem tendsto_covariance_of_pure (ht : IsTranslationInvariant ν)
    (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν)
    (hX : MemLp X 2 ν.toMeasure) (hY : MemLp Y 2 ν.toMeasure) :
    Tendsto (fun a : Site => covariance X (Y ∘ shift a) ν.toMeasure) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : 0 < ε/4 := by positivity
  obtain ⟨S,F,hF⟩ := exists_cylinder_variance hX (variance_nonneg Y ν.toMeasure) hq
  have hf : MemLp (observe F) 2 ν.toMeasure :=
    (observe F).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨T,G,hG⟩ := exists_cylinder_variance hY
    (variance_nonneg (observe F) ν.toMeasure) hq
  have hh : MemLp (observe G) 2 ν.toMeasure :=
    (observe G).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hlim := tendsto_lagCovariance_of_pure hp hg (observe F) G
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ hq)] with a ha
  have hshift : MeasurePreserving (shift a) ν.toMeasure ν.toMeasure := ht a
  have hY' := hY.comp_measurePreserving hshift
  have hh' := hh.comp_measurePreserving hshift
  have h₁ : |covariance X (Y ∘ shift a) ν.toMeasure -
      covariance (observe F) (Y ∘ shift a) ν.toMeasure| ≤ ε/4 := by
    rw [← covariance_sub_left hX hf hY']
    apply le_of_sq_le_sq _ hq.le
    rw [sq_abs]
    refine (covariance_sq_le (hX.sub hf) hY').trans ?_
    rw [show variance (Y ∘ shift a) ν.toMeasure = variance Y ν.toMeasure from
      hshift.variance_fun_comp hY.aemeasurable]
    exact hF
  have h₂ : |covariance (observe F) (Y ∘ shift a) ν.toMeasure -
      covariance (observe F) (observe G ∘ shift a) ν.toMeasure| ≤ ε/4 := by
    rw [← covariance_sub_right hf hY' hh']
    apply le_of_sq_le_sq _ hq.le
    rw [sq_abs]
    refine (covariance_sq_le hf (hY'.sub hh')).trans ?_
    rw [variance_shift_sub ht a hY hh,mul_comm]
    exact hG
  have h₃ : |covariance (observe F) (observe G ∘ shift a) ν.toMeasure| < ε/4 := by
    rw [covariance_eq_sub hf hh']
    rw [Real.dist_eq,sub_zero] at ha
    exact ha
  rw [Real.dist_eq,sub_zero]
  exact three_errors h₁ h₂ h₃

open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState ReflectionPositive axisReflection diagonalReflection signedPermutation)

/-- Assemble the general lattice input. Only the spatial symmetries and
reflection inequalities remain in addition to stationarity and Gibbs purity. -/
theorem reflectionPositive_of_pure (ht : IsTranslationInvariant ν)
    (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν)
    (hc : ∀ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
      MeasurePreserving (fun ω : SpinConfiguration N => ω ∘ signedPermutation π ε)
        ν.toMeasure ν.toMeasure)
    (ha : ∀ (i : Fin 3) (k : ℤ),
      ReflectionPositive ν.toMeasure {x | k ≤ 2 * x i} (axisReflection i k))
    (hd : ∀ i j : Fin 3, i ≠ j → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ k : ℤ,
      ReflectionPositive ν.toMeasure {x | k ≤ x i + ε * x j} (diagonalReflection i j ε k)) :
    IsReflectionPositiveState ν.toMeasure :=
  ⟨ht,fun _ _ _ _ _ _ hF hG => tendsto_covariance_of_pure ht hp hg hF.memLp hG.memLp,hc,ha,hd⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
