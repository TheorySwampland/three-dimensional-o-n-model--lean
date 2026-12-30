module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight

/-! A degree-six spectral cap gives the degree-eight cap for real-time derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time

open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence (transform transform_along along)

open MeasureTheory Set
open Critical.Rotation (EnergyPoint)
open scoped ENNReal

variable {σ : Measure EnergyPoint} {C : ℝ}

theorem column_cap (h : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight 6) :
    (column σ).map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight 8 := by
  let f (x : ℝ) := ENNReal.ofReal (x^2)
  have hf : Measurable f := by unfold f; fun_prop
  have he : (column σ).map Prod.fst = (σ.map Prod.fst).withDensity f := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_fst hs,column,withDensity_apply _ (measurable_fst hs),
      withDensity_apply _ hs,setLIntegral_map hs hf measurable_fst]
  rw [he]
  have hs : (Spectral.weight 6).withDensity f = Spectral.weight 8 := by
    rw [Spectral.weight,Spectral.weight,← withDensity_mul _ (Spectral.measurable_power 6) hf]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    dsimp only [Pi.mul_apply,f]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx'.le _)]
    congr 1
    norm_num
    ring
  rw [← hs,← withDensity_smul_measure]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [withDensity_apply _ hs,withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono Set.Subset.rfl h) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time
end
