module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Response

/-! A strict upper bound for a finite zero-field row controls all the
corresponding field labels at every sufficiently small positive time.
The cutoff for the field may depend on the finite graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open Filter NonGaussian NonGaussian.Bridge
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Bridge.Graph V E)
  {q : V → ℝ} {B : V → Prop} {b : V} {M T δ : ℝ}

theorem small_labels (hq : 0 ≤ q) (h : ∀ x, B x → response G q b x ≤ M)
    (hT : M < T) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, B x →
      response (added G b) (table q t) (some x) none ≤ t/2 * T := by
  refine eventually_all.mpr fun x => ?_
  by_cases hx : B x
  · have hc : Tendsto (fun t => response (added G b) (table q t) (some b) (some x))
        (𝓝[>] 0) (𝓝 (response G q b x)) := by
      rw [← response_zero G q b b x]
      exact ((continuous_response _ _ _).comp (table_continuous q)).continuousWithinAt
    filter_upwards [hc.eventually (gt_mem_nhds ((h x hx).trans_lt hT)),self_mem_nhdsWithin]
      with t ht ht' _
    exact (response_bound G hq (le_of_lt ht') b x).trans
      (mul_le_mul_of_nonneg_left (le_of_lt ht) (div_nonneg (le_of_lt ht') zero_le_two))
  · exact Eventually.of_forall fun _ h => (hx h).elim

theorem small_scale (hδ : 0 < δ) (T : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t/2 * T ≤ δ * Real.sqrt t := by
  have hc : Tendsto (fun t => Real.sqrt t * T) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousWithinAt
    simpa only [Real.sqrt_zero,zero_mul] using h.mul_const T
  filter_upwards [hc.eventually (gt_mem_nhds (show 0 < 2*δ by positivity)),self_mem_nhdsWithin]
    with t ht ht'
  have hh := mul_le_mul_of_nonneg_left (le_of_lt ht) (Real.sqrt_nonneg t)
  rw [← mul_assoc,Real.mul_self_sqrt (le_of_lt ht')] at hh
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
