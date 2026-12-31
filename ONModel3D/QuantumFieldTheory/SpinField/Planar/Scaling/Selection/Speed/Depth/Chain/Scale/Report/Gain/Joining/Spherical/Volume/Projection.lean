module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Gap

/-! A bounded chart has a uniform lower density. All centres are projected with the same chart, so the bound applies to a union in one step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

theorem chart_short (z : Space) (x y : Point 2) :
    dist (chart z x) (chart z y) ≤ radius (x-y) := by
  rw [chart_dist]
  refine mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_
  exact Real.sqrt_le_one.mpr ((mul_le_of_le_one_right (unit_pos x).le (unit_le y)).trans (unit_le x))

theorem unit_lower {K : ℝ} (x : Point 2) (h : radius x ≤ 2*K) :
    (1+K^2)⁻¹ ≤ unit x := by
  have hp : 0 ≤ radius x := Real.sqrt_nonneg _
  rw [unit,inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ hp h 2]

theorem area_lower {K : ℝ} (hz : ‖z‖ = 1) {E : Set Space} (hE : MeasurableSet E)
    {U : Set (Point 2)} (hU : MeasurableSet U) (h : MapsTo (chart z) U E)
    (hk : ∀ x ∈ U, radius x ≤ 2*K) :
    volume.real U ≤ (1+K^2)^3 * area.real E := by
  have he : ENNReal.ofReal (((1+K^2)⁻¹)^3) * volume U ≤ area E := by
    rw [area_apply hz hE]
    refine le_trans (b := ∫⁻ _ in U, ENNReal.ofReal (((1+K^2)⁻¹)^3)) ?_ ?_
    · rw [lintegral_const,Measure.restrict_apply_univ]
    refine le_trans (b := ∫⁻ x in U, jac x) ?_ (lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl)
    exact setLIntegral_mono' hU fun x hx =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (unit_lower x (hk x hx)) _)
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),inv_pow] at ht
  exact (inv_mul_le_iff₀ (by positivity)).mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
