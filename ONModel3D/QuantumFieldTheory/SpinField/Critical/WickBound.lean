module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Pressure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Convert finite Wick bounds into the pressure estimate on scalar
sources. This route is used for the one-component model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The even-moment Gaussian bound sums to an exponential estimate,
with its exact factor one half. -/
theorem integral_cosh_le_of_wick {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
    {X : Ω → ℝ} (hX : Continuous X) {V : ℝ}
    (hw : ∀ k : ℕ, (∫ ω, (X ω)^(2*k) ∂ρ.toMeasure) ≤
      ((2*k).factorial : ℝ) / (2^k * k.factorial) * V^k) :
    (∫ ω, Real.cosh (X ω) ∂ρ.toMeasure) ≤ Real.exp (V / 2) := by
  let t (k : ℕ) (ω : Ω) := (X ω)^(2*k) / ((2*k).factorial : ℝ)
  have hm (k : ℕ) : Continuous (t k) := (hX.pow _).div_const _
  have ht (ω : Ω) : HasSum (fun k => t k ω) (Real.cosh (X ω)) := Real.hasSum_cosh _
  have hsum : HasSum (fun k => ∫ ω, t k ω ∂ρ.toMeasure)
      (∫ ω, Real.cosh (X ω) ∂ρ.toMeasure) := by
    refine hasSum_integral_of_dominated_convergence t
      (fun k => (hm k).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => (ht ω).summable) ?_ (Eventually.of_forall ht)
    · exact (Real.norm_of_nonneg
        (div_nonneg ((even_two_mul k).pow_nonneg (X ω)) (by positivity))).le
    · have he (ω : Ω) := (ht ω).tsum_eq
      simp_rw [he]
      exact (Real.continuous_cosh.comp hX).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← hsum.tsum_eq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine hsum.summable.tsum_le_tsum (fun k => ?_)
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) (V/2))
  unfold t
  rw [integral_div, smul_eq_mul, inv_mul_eq_div, div_pow]
  apply (div_le_iff₀ (by positivity : 0 < ((2*k).factorial : ℝ))).mpr
  refine (hw k).trans_eq ?_
  field_simp

theorem IsCriticalSpinState.exp_eq_cosh (hν : IsCriticalSpinState ν)
    (i : Fin N) (S : Finset Site) (c : Site → ℝ) :
    (∫ σ, Real.exp (weightedSpin S c σ i) ∂ν.toMeasure) =
      ∫ σ, Real.cosh (weightedSpin S c σ i) ∂ν.toMeasure := by
  have hx := continuous_weightedSpin_apply N S c i
  have hp : Continuous fun σ : SpinConfiguration N => Real.exp (weightedSpin S c σ i) :=
    Real.continuous_exp.comp hx
  have hn : Continuous fun σ : SpinConfiguration N => Real.exp (-weightedSpin S c σ i) :=
    Real.continuous_exp.comp hx.neg
  have he : (∫ σ, Real.exp (-weightedSpin S c σ i) ∂ν.toMeasure) =
      ∫ σ, Real.exp (weightedSpin S c σ i) ∂ν.toMeasure := by
    have hv (v : SpinSpace N) : LinearIsometryEquiv.neg ℝ v = -v := rfl
    simpa only [weightedSpin_rotate, hv, PiLp.neg_apply] using
      hν.integral_rotate (LinearIsometryEquiv.neg ℝ) hp
  simp only [Real.cosh_eq, integral_div, integral_add
    (hp.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hn.integrable_of_hasCompactSupport (.of_compactSpace _)), he]
  ring

/-- Signed coefficients are reduced to positive ones at each even order,
without any absolute-value replacement of the underlying random spins. -/
theorem componentPressure_of_wick (hν : IsCriticalSpinState ν) (hpos : HasPositiveSpinMoments ν)
    (hw : ∀ (i : Fin N) (S : Finset Site) (c : Site → ℝ), (∀ x ∈ S, 0 ≤ c x) →
      ∀ k : ℕ, (∫ σ, (weightedSpin S c σ i)^(2*k) ∂ν.toMeasure) ≤
        ((2*k).factorial : ℝ) / (2^k * k.factorial) *
          (∫ σ, (weightedSpin S c σ i)^2 ∂ν.toMeasure)^k) :
    HasComponentPressure ν := by
  intro i S c
  simp_rw [← weightedSpin_apply]
  rw [hν.exp_eq_cosh, mul_comm (2 : ℝ) (N : ℝ), ← div_div]
  apply integral_cosh_le_of_wick ν (continuous_weightedSpin_apply N S c i)
  intro k
  rw [← hν.integral_weightedSpin_sq _ _ i]
  exact (hpos.power_le_abs i S c (2*k)).trans
    (hw i S (fun x => |c x|) (fun _ _ => abs_nonneg _) k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
