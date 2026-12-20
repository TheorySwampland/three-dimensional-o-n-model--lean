module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Transverse
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Periodic

/-! Signed axial sources and thermodynamic passage for the pressure
estimate. Each source has only finitely many sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem integral_exp_series {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
    {X : Ω → ℝ} (hc : Continuous X) :
    HasSum (fun k : ℕ => (∫ ω, (X ω)^k ∂ρ.toMeasure) / (k.factorial : ℝ))
      (∫ ω, Real.exp (X ω) ∂ρ.toMeasure) := by
  simp_rw [← integral_div]
  refine hasSum_integral_of_dominated_convergence
    (fun k ω => ‖X ω‖^k / (k.factorial : ℝ))
    (fun k => ((hc.pow k).div_const _).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => (exp_series _).summable) ?_
    (Eventually.of_forall fun ω => exp_series _)
  · rw [norm_div, norm_pow, Real.norm_natCast]
  · simp_rw [fun ω => (exp_series ‖X ω‖).tsum_eq]
    exact hc.norm.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem HasPositiveSpinMoments.exp_le_abs (h : HasPositiveSpinMoments ν)
    (i : Fin N) (S : Finset Site) (c : Site → ℝ) :
    (∫ σ, Real.exp (weightedSpin S c σ i) ∂ν.toMeasure) ≤
      ∫ σ, Real.exp (weightedSpin S (fun x => |c x|) σ i) ∂ν.toMeasure := by
  refine hasSum_le (fun k => ?_) (integral_exp_series ν (continuous_weightedSpin_apply N S c i))
    (integral_exp_series ν (continuous_weightedSpin_apply N S (fun x => |c x|) i))
  exact div_le_div_of_nonneg_right (h.power_le_abs i S c k) (by positivity)

/-- On internally invariant stationary laws, nonnegative single-axis
sources suffice for the full signed bound. -/
theorem HasTransverseComparison.pressure (h : HasTransverseComparison ν)
    (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) :
    HasComponentPressure ν := by
  intro i S c
  simp_rw [← weightedSpin_apply]
  exact (hp.exp_le_abs i S c).trans (h.exp_le hs ht i S _ (fun x _ => abs_nonneg _))

theorem continuous_spinForm (N : ℕ+) (S : Finset Site) (c : Site → ℝ) :
    Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) => spinForm ν S c :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_spinTwoPoint N _)

/-- It is enough to have the pressure estimate eventually for each fixed
finite support. In particular the supports can be required to embed in
the finite quotients used to produce an infinite-volume state. -/
theorem componentPressure_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {ρ : ι → ProbabilityMeasure (SpinConfiguration N)}
    (hρ : Tendsto ρ l (𝓝 ν))
    (hp : ∀ (i : Fin N) (S : Finset Site) (c : Site → ℝ), ∀ᶠ r in l,
      (∫ σ, Real.exp (weightedSpin S c σ i) ∂(ρ r).toMeasure) ≤
        Real.exp (spinForm (ρ r) S (fun x => |c x|) / (2 * (N : ℝ)))) :
    HasComponentPressure ν := by
  intro i S c
  simp_rw [← weightedSpin_apply]
  have hc : Continuous fun η : ProbabilityMeasure (SpinConfiguration N) =>
      ∫ σ, Real.exp (weightedSpin S c σ i) ∂η.toMeasure :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, (continuous_weightedSpin_apply N S c i).rexp⟩ : C(SpinConfiguration N,ℝ))
  have hd : Continuous fun η : ProbabilityMeasure (SpinConfiguration N) =>
      Real.exp (spinForm η S (fun x => |c x|) / (2 * (N : ℝ))) :=
    ((continuous_spinForm N S _).div_const _).rexp
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hρ)
    (hd.continuousAt.tendsto.comp hρ) (hp i S c)

theorem symmetric_torus (N : ℕ+) (β : ℝ) {T : Type} [Fintype T] [AddCommGroup T]
    (p : Site →+ T) : IsSpinSymmetric (torusState N β p) :=
  fun U => ⟨(rotateConfig U).measurable,
    congrArg ProbabilityMeasure.toMeasure (rotate_torusState β p U)⟩

theorem componentPressure_of_periodic_limit {β : ℕ → ℝ} {φ : ℕ → ℕ}
    (hβ : ∀ᶠ r in atTop, 0 ≤ β r)
    (hu : Tendsto (fun r => torusState N (β r) (dyadicProjection (φ r))) atTop (𝓝 ν))
    (hc : ∀ᶠ r in atTop,
      HasTransverseComparison (torusState N (β r) (dyadicProjection (φ r)))) :
    HasComponentPressure ν := by
  apply componentPressure_of_tendsto hu
  intro i S c
  filter_upwards [hβ, hc] with r hr h
  have hp := h.pressure (symmetric_torus _ _ _) (stationary_torusState _ _ _)
    (positive_torus _ hr _) i S c
  simpa only [weightedSpin_apply] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
