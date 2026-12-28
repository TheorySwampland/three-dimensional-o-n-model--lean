module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

/-! Passage from the square-integrable speed envelope to the exact
dilation law on each individual cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Speed (spacing time cost)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ℓ β : ℝ} {H : ℝ → ℝ}

/-- The preceding grid point controls the derivative at any intermediate
real time. Both the envelope and the smoothing error vanish there. -/
theorem deriv_tendsto_zero (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    {G : ℝ → ℝ} (hG : Speed.Bound H β G) : Tendsto (deriv G) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := hG
  obtain ⟨D, hD, hc⟩ := hH.compare
  apply tendsto_of_seq_tendsto
  intro t ht
  obtain ⟨k, hk, hw⟩ := Speed.exists_preceding 0 hℓ ht
  have hu := (Speed.tendsto_time 0 hℓ).comp hk
  have hv := ((hH.tendsto_cost 0 hℓ hβ).comp hk).const_mul (C * D)
  rw [mul_zero] at hv
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hv
  filter_upwards [ht.eventually hb, hu.eventually hc, hu.eventually_ge_atTop 0, hw]
    with j hj hj' hj₀ hw'
  have he := Speed.error_antitone hβ hj₀ (hj₀.trans hw'.1) hw'.1
  have hc' := (hj' (t j) hw').2
  simp only [Function.comp_apply, cost, mul_assoc, mul_add D]
  exact hj.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add hc' (he.trans (le_mul_of_one_le_left (Speed.error_pos _ _).le hD))) hC)

/-- In particular, the speed hypothesis used for selection already
determines the exponent of every fixed point by a two-point moment. -/
theorem scales_of_speed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hb : ∀ i : Separate.Test, Speed.Bound H β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t)))) :
    ∀ μ ∈ clusterLaws ν S p, Scales μ (-rate μ p) := by
  intro μ hμ
  obtain ⟨Δ, hd⟩ := (scales_iff_deriv_tendsto_zero hν hS hp).mpr
    (fun i => deriv_tendsto_zero hℓ hβ hH (hb i)) μ hμ
  rwa [rate_eq_neg hν hS hp hμ hd, neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
