module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Average

/-! With no drift the angular average preserves all nonnegative radial
tests. The radial factor need not be bounded or integrable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory PhaseDiagram
open scoped ENNReal

variable {m : ℕ} {Δ : ℝ} {H : (Fin m → ℂ) → ℝ}

theorem angular (Δ : ℝ) (hH : Measurable H) (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1)
    (T : Fin m → ℝ) :
    (∫⁻ u, ENNReal.ofReal (Polar.weight Δ T u) * ENNReal.ofReal (H (Polar.points T u))
      ∂XY.product (Fin m)) =
    ∫⁻ u, ENNReal.ofReal (Polar.weight Δ T u) * ENNReal.ofReal (average Δ H T)
      ∂XY.product (Fin m) := by
  have h := tested_integrable Δ hH hp T
  have ht : 0 ≤ᵐ[XY.product (Fin m)] fun u => Polar.weight Δ T u * H (Polar.points T u) :=
    ae_of_all _ fun u => mul_nonneg (Polar.weight_pos _ _ _).le (hp _).1
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (weight_integrable Δ T)
      (ae_of_all _ fun u => (Polar.weight_pos Δ T u).le)]
  simp_rw [← ENNReal.ofReal_mul (Polar.weight_pos Δ T _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal h ht]
  change ENNReal.ofReal (tested Δ H T) =
    ENNReal.ofReal (mass Δ T) * ENNReal.ofReal (tested Δ H T / mass Δ T)
  rw [← ENNReal.ofReal_mul (mass_pos Δ T).le, mul_div_cancel₀ _ (mass_pos Δ T).ne']

theorem polar (hΔ : 0 < Δ) {f : (Fin m → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂Polar.law m Δ 0) =
      ∫⁻ T, ∫⁻ u, ENNReal.ofReal (Polar.base Δ T) * ENNReal.ofReal (Polar.weight Δ T u) *
        f (Polar.points T u) ∂XY.product (Fin m) ∂Polar.radii m := by
  have hd := (Polar.continuous_density (m := m) Δ 0).measurable.ennreal_ofReal
  rw [Polar.law_eq m hΔ 0, lintegral_withDensity_eq_lintegral_mul _ hd hf,
    ← (Polar.points_preserving m).lintegral_comp (hd.mul hf),
    lintegral_prod _ (by exact ((hd.mul hf).comp Polar.continuous_points.measurable).aemeasurable)]
  simp only [Pi.mul_apply, Function.uncurry, Polar.density_points_zero hΔ,
    ENNReal.ofReal_mul (Polar.base_pos hΔ _).le]

def RadialTest (f : (Fin m → ℂ) → ℝ≥0∞) :=
  ∀ z z', radii z = radii z' → f z = f z'

theorem free (hΔ : 0 < Δ) (hH : Measurable H) (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1)
    {f : (Fin m → ℂ) → ℝ≥0∞} (hf : Measurable f) (hr : RadialTest f) :
    (∫⁻ z, f z * ENNReal.ofReal (H z) ∂Polar.law m Δ 0) =
      ∫⁻ z, f z * ENNReal.ofReal (average Δ H (radii z)) ∂Polar.law m Δ 0 := by
  have hm := (measurable_average Δ hH).comp continuous_radii.measurable
  erw [polar hΔ (hf.mul hH.ennreal_ofReal), polar hΔ (hf.mul hm.ennreal_ofReal)]
  refine lintegral_congr_ae ?_
  filter_upwards [Polar.radii_pos m] with T hT
  have he (u) : f (Polar.points T u) = f (Polar.points T 1) :=
    hr _ _ ((radii_points hT _).trans (radii_points hT _).symm)
  have hw : Measurable (Polar.weight Δ T) :=
    (continuous_weight Δ).measurable.comp (measurable_const.prodMk measurable_id)
  have hk : Measurable (fun u => H (Polar.points T u)) :=
    hH.comp (Polar.continuous_points.measurable.comp (measurable_const.prodMk measurable_id))
  simp only [Pi.mul_apply, Function.comp_apply, he, radii_points hT,
    mul_mul_mul_comm (ENNReal.ofReal (Polar.base Δ T)) _ (f (Polar.points T 1))]
  erw [lintegral_const_mul _ (hw.ennreal_ofReal.mul hk.ennreal_ofReal),
    lintegral_const_mul _ (hw.ennreal_ofReal.mul measurable_const), angular Δ hH hp]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
