module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Project
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! The mean squares of predictions with a common modulus of continuity converge along a
weakly convergent sequence of laws. The limit is the mean square of the prediction for the
limit law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {Ω X : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : ℕ → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} {ρ : Ω → X} {Y : Ω → ℝ}

theorem integrable_of_compact {F : Ω → ℝ} (hF : Continuous F) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable F μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩).integrable μ

theorem tendsto_mean (h : Tendsto μ atTop (𝓝 ν)) {F : Ω → ℝ} (hF : Continuous F) :
    Tendsto (fun k => ∫ ω, F ω ∂(μ k).toMeasure) atTop (𝓝 (∫ ω, F ω ∂ν.toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Uniformly convergent readings under weakly convergent laws. -/
theorem tendsto_reading (h : Tendsto μ atTop (𝓝 ν)) (hρ : Continuous ρ) {G : ℕ → X →ᵇ ℝ} {g : X →ᵇ ℝ}
    (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun k => ∫ ω, G k (ρ ω) ∂(μ k).toMeasure) atTop (𝓝 (∫ ω, g (ρ ω) ∂ν.toMeasure)) := by
  have cG (G : X →ᵇ ℝ) : Continuous fun ω => G (ρ ω) := G.continuous.comp hρ
  have h1 := tendsto_mean h (cG g)
  have h2 : Tendsto (fun k => ∫ ω, G k (ρ ω) ∂(μ k).toMeasure - ∫ ω, g (ρ ω) ∂(μ k).toMeasure)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hG)
    rw [← integral_sub (integrable_of_compact (cG (G k)) _) (integrable_of_compact (cG g) _)]
    refine (norm_integral_le_of_norm_le_const (C := ‖G k - g‖) (ae_of_all _ fun ω =>
      (G k - g).norm_coe_le_norm (ρ ω))).trans_eq ?_
    simp
  simpa using h2.add h1

/-- A continuous reading which pairs like the observable is its prediction. -/
theorem condExp_eq (hρ : Continuous ρ) (hY : Continuous Y) (m : X →ᵇ ℝ)
    (h : ∀ ψ : X → ℝ, Continuous ψ →
      ∫ ω, ψ (ρ ω) * m (ρ ω) ∂ν.toMeasure = ∫ ω, ψ (ρ ω) * Y ω ∂ν.toMeasure) :
    ν.toMeasure[Y | MeasurableSpace.comap ρ inferInstance] =ᵐ[ν.toMeasure] fun ω => m (ρ ω) := by
  have hm : MeasurableSpace.comap ρ inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hρ.measurable.comap_le
  have cm : Continuous fun ω => m (ρ ω) := m.continuous.comp hρ
  have cd : Continuous fun ω => Y ω - m (ρ ω) := hY.sub cm
  have cf : Continuous fun ω => ((Y ω - m (ρ ω) : ℝ) : ℂ) := Complex.continuous_ofReal.comp cd
  have hL : MemLp (fun ω => ((Y ω - m (ρ ω) : ℝ) : ℂ)) 2 ν.toMeasure :=
    cf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h1 := condExp_le (μ := ν.toMeasure) (ρ := ρ) hρ.measurable hL le_rfl fun g hg _ => by
    have e (ω : Ω) : (g (ρ ω) * (starRingEnd ℂ) ((Y ω - m (ρ ω) : ℝ) : ℂ)).re =
        (g (ρ ω)).re * Y ω - (g (ρ ω)).re * m (ρ ω) := by
      rw [Complex.conj_ofReal, Complex.re_mul_ofReal, mul_sub]
    have cg : Continuous fun ω => (g (ρ ω)).re := Complex.continuous_re.comp (hg.comp hρ)
    simp only [e]
    rw [integral_sub (integrable_of_compact (cg.fun_mul hY) _)
      (integrable_of_compact (cg.fun_mul cm) _),
      h (fun x => (g x).re) (Complex.continuous_re.comp hg), sub_self, zero_mul]
  have h2 : ν.toMeasure[fun ω => ((Y ω - m (ρ ω) : ℝ) : ℂ) | MeasurableSpace.comap ρ inferInstance]
      =ᵐ[ν.toMeasure] 0 := by
    have h3 : MemLp (ν.toMeasure[fun ω => ((Y ω - m (ρ ω) : ℝ) : ℂ) |
        MeasurableSpace.comap ρ inferInstance]) 2 ν.toMeasure := hL.condExp one_le_two
    have h4 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm h3.aestronglyMeasurable).mp h3)).mp
        (le_antisymm (h1.trans_eq (zero_pow two_ne_zero)) (integral_nonneg fun ω => sq_nonneg _))
    filter_upwards [h4] with ω hω
    simpa using hω
  have h5 := Complex.reCLM.comp_condExp_comm (m := MeasurableSpace.comap ρ inferInstance)
    (hL.integrable one_le_two)
  have h6 : Complex.reCLM ∘ (fun ω => ((Y ω - m (ρ ω) : ℝ) : ℂ)) = Y - fun ω => m (ρ ω) := by
    funext ω
    simp
  rw [h6] at h5
  have h7 := condExp_sub (integrable_of_compact hY ν.toMeasure) (integrable_of_compact cm ν.toMeasure)
    (MeasurableSpace.comap ρ inferInstance)
  have h8 : ν.toMeasure[fun ω => m (ρ ω) | MeasurableSpace.comap ρ inferInstance] =
      fun ω => m (ρ ω) :=
    condExp_of_stronglyMeasurable hm
      ((m.continuous.measurable.comp (comap_measurable ρ)).stronglyMeasurable)
      (integrable_of_compact cm _)
  filter_upwards [h2, h5, h7] with ω w2 w5 w7
  rw [h8] at w7
  simp only [Function.comp_apply, w2, Pi.zero_apply, map_zero] at w5
  rw [← w5, Pi.sub_apply] at w7
  linarith

/-- The convergence of the mean squares of the predictions. -/
theorem tendsto_square (h : Tendsto μ atTop (𝓝 ν)) (hρ : Continuous ρ) (hY : Continuous Y)
    {m : ℕ → X →ᵇ ℝ} {K : ℝ} (hK : ∀ k x, |m k x| ≤ K) {ω₀ : ℝ → ℝ} (hω : Tendsto ω₀ (𝓝 0) (𝓝 0))
    (hm : ∀ k x y, |m k x - m k y| ≤ ω₀ (dist x y))
    (hp : ∀ᶠ k in atTop, ∀ ψ : X → ℝ, Continuous ψ → ∫ ω, ψ (ρ ω) * m k (ρ ω) ∂(μ k).toMeasure =
      ∫ ω, ψ (ρ ω) * Y ω ∂(μ k).toMeasure) {s : X → ℝ} (hs : Continuous s) :
    Tendsto (fun k => ∫ ω, s (ρ ω) * m k (ρ ω) ^ 2 ∂(μ k).toMeasure) atTop
      (𝓝 (∫ ω, s (ρ ω) * (ν.toMeasure[Y | MeasurableSpace.comap ρ inferInstance]) ω ^ 2
        ∂ν.toMeasure)) := by
  let A : Set (X →ᵇ ℝ) := Set.range m
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-K) K) isCompact_Icc A ?_ ?_
    · rintro f x ⟨k, rfl⟩
      exact abs_le.mp (hK k x)
    · refine Metric.equicontinuous_of_continuity_modulus ω₀ hω _ ?_
      rintro x y ⟨f, k, rfl⟩
      rw [Real.dist_eq]
      exact hm k x y
  let S : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨s, hs⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨g, -, φ, hφ, hg⟩ := hA.tendsto_subseq (x := fun n => m (ns n))
    fun n => subset_closure ⟨ns n, rfl⟩
  have hn : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hμ : Tendsto (fun n => μ (ns (φ n))) atTop (𝓝 ν) := h.comp hn
  refine ⟨φ, ?_⟩
  have h1 := condExp_eq (ν := ν) hρ hY g fun ψ hψ => by
    let P : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨ψ, hψ⟩
    have h2 := tendsto_reading hμ hρ (tendsto_const_nhds.mul hg : Tendsto
      (fun n => P * m (ns (φ n))) atTop (𝓝 (P * g)))
    have h3 := tendsto_mean hμ ((hψ.comp hρ).mul hY)
    refine tendsto_nhds_unique h2 (h3.congr' ?_)
    filter_upwards [hn.eventually hp] with n h4
    exact (h4 ψ hψ).symm
  have h5 := tendsto_reading hμ hρ (tendsto_const_nhds.mul (hg.pow 2) : Tendsto
    (fun n => S * m (ns (φ n)) ^ 2) atTop (𝓝 (S * g ^ 2)))
  have h6 : ∫ ω, s (ρ ω) * (ν.toMeasure[Y | MeasurableSpace.comap ρ inferInstance]) ω ^ 2
      ∂ν.toMeasure = ∫ ω, (S * g ^ 2) (ρ ω) ∂ν.toMeasure := by
    refine integral_congr_ae (h1.mono fun ω hω => ?_)
    dsimp only
    rw [hω]
    rfl
  rw [h6]
  exact h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
