module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Path
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Support
import Mathlib.Tactic.Linarith

/-! The dual endpoint comparison for the observed segment, integrated over
interpolation time. The support at each time uses the posterior drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport
open scoped NNReal

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {π : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure π]
variable {K : Set (ι → ℝ)} {φ ψ : (ι → ℝ) → ℝ} {H : ℝ≥0}

theorem path_supported (hK : IsCompact K) (hk : Convex ℝ K) (hc : RegularCost c L)
    (hφ : LipschitzWith H φ) (hi : Integrable id π)
    (hπ : ∀ᵐ u ∂π, displacement u ∈ K) (hσ : 0 < σ) {s : ℝ} (hs : 0 < s) :
    SupportedAt (pathValue π K c φ σ) s (loss π c σ s / 2 - ∫ u, cost c u ∂π) := by
  obtain ⟨v, hv⟩ := hπ.exists
  let A := ∫ u, tableCost c (drift π s σ (read (point s) σ u)) ∂π.prod (noise ι)
  have hE := envelope_lipschitz hK ⟨_, hv⟩ hc.contDiff.continuous hφ s
  have hd := (centered_deriv hE hi hσ s).sub (((hasDerivAt_id' s).sub_const s).mul_const A)
  refine ⟨_, _, hd, ?_, fun t hst => path_shift_le hK hk hc hφ hi hπ hσ hs hst, ?_⟩
  · simp only [Pi.sub_apply, sub_self, zero_smul, add_zero, zero_mul, sub_zero, pathValue]
  · unfold A
    linarith only [loss_le_jensen hc hi hσ s]

theorem path_integral (hK : IsCompact K) (hk : Convex ℝ K) (hc : RegularCost c L)
    (hφ : LipschitzWith H φ) (hi : Integrable id π)
    (hπ : ∀ᵐ u ∂π, displacement u ∈ K) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, loss π c σ s) / 2 - (∫ u, cost c u ∂π) ≤
      pathValue π K c φ σ 1 - pathValue π K c φ σ 0 := by
  have hl := continuous_loss hc hσ π
  have hh := integral_le_sub_of_supported zero_lt_one
    (continuous_path hK hc.contDiff.continuous hφ hi hπ σ).continuousOn
    ((hl.div_const 2).sub (continuous_const (y := ∫ u, cost c u ∂π)))
    (fun _ hs => path_supported hK hk hc hφ hi hπ hσ hs.1)
  simp only [Pi.sub_apply, intervalIntegral.integral_sub
    ((hl.div_const 2).intervalIntegrable _ _) (intervalIntegrable_const),
    intervalIntegral.integral_div, intervalIntegral.integral_const,
    sub_zero, one_smul] at hh
  exact hh

theorem observed_map {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {W : Ω → E} (hW : Measurable W) (σ : ℝ) :
    observed μ W σ = observed (μ.map W) id σ := by
  have hm := Measure.map_prod_map μ (noise ι) hW measurable_id
  rw [Measure.map_id] at hm
  rw [observed, observed, hm,
    Measure.map_map (measurable_read measurable_id σ) (hW.prodMap measurable_id)]
  rfl

theorem integral_observed_eq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {W : Ω → E} (hW : Measurable W) (σ : ℝ) (hφ : Measurable φ) :
    (∫ z, φ z ∂observed μ W σ) = ∫ u, φ (read W σ u) ∂μ.prod (noise ι) :=
  integral_map (measurable_read hW σ).aemeasurable hφ.aestronglyMeasurable

variable {μ ν : Measure (ι → ℝ)}

omit [IsProbabilityMeasure π] in
theorem path_zero (hK : IsCompact K) (hne : K.Nonempty) (hc : Continuous c)
    (hφ : Continuous φ) (hp : IsPlan μ ν π) (σ : ℝ) :
    pathValue π K c φ σ 0 = ∫ z, φ z ∂observed μ id σ := by
  have he : point (ι := ι) 0 = Prod.fst := by ext u i; simp [point]
  rw [pathValue, he, ← hp.fst, ← observed_map π measurable_fst σ,
    integral_observed_eq π measurable_fst σ hφ.measurable]
  simp only [envelope_zero hK hne hc hφ]

theorem path_one {J : ℝ≥0} (hK : IsCompact K) (hne : K.Nonempty) (hc : Continuous c)
    (hφ : LipschitzWith H φ) (hψ : LipschitzWith J ψ)
    (hle : ∀ x y, φ x + ψ y ≤ cost c (x, y))
    (hp : IsPlan μ ν π) (hi : Integrable id π) (σ : ℝ) :
    pathValue π K c φ σ 1 ≤ -(∫ z, ψ z ∂observed ν id σ) := by
  have he : point (ι := ι) 1 = Prod.snd := by ext u i; simp [point]
  have hj : π.map (point 1) = ν := he ▸ hp.snd
  rw [← hj, ← observed_map π (continuous_point 1).measurable σ,
    integral_observed_eq π (continuous_point 1).measurable σ hψ.continuous.measurable,
    ← integral_neg]
  exact integral_mono (integrable_path hK hne hc hφ hi 1 σ)
    (integrable_lipschitz_comp hψ (integrable_read (integrable_point hi 1) σ)).neg
    (fun _ => envelope_one hK hne hc hφ.continuous hle _)

/-- Comparing a feasible dual with the original plan leaves at least half the
integrated prediction error. No regularity of a measurable optimal map is used. -/
theorem loss_le_dual_drop {J : ℝ≥0} (hK : IsCompact K) (hk : Convex ℝ K)
    (hc : RegularCost c L) (hφ : LipschitzWith H φ) (hψ : LipschitzWith J ψ)
    (hle : ∀ x y, φ x + ψ y ≤ cost c (x, y)) (hp : IsPlan μ ν π)
    (hi : Integrable id π) (hπ : ∀ᵐ u ∂π, displacement u ∈ K) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, loss π c σ s) / 2 ≤
      (∫ u, cost c u ∂π) -
        ((∫ z, φ z ∂observed μ id σ) + ∫ w, ψ w ∂observed ν id σ) := by
  obtain ⟨v, hv⟩ := hπ.exists
  have hn : K.Nonempty := ⟨_, hv⟩
  have h0 := path_zero hK hn hc.contDiff.continuous hφ.continuous hp σ
  have h1 := path_one hK hn hc.contDiff.continuous hφ hψ hle hp hi σ
  have h := path_integral hK hk hc hφ hi hπ hσ
  linarith only [h, h0, h1]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
