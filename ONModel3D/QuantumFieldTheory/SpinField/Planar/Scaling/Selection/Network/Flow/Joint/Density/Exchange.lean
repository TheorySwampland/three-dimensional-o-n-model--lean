module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Average

/-! Integrate a stationary test through the common bounded lift.
An integrable weight at the chosen parameter suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open Letter.Period Letter.Period.Magnetic.Germ
open Table (Map)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Y} {f : Y → Ω} {g : Y → ℝ}
    (hf : Measurable f) (hg : Integrable g ν)

include hf hg in
theorem integrable (T : Map Ω) : Integrable (fun y => g y * T (f y)) ν := by
  refine (hg.abs.mul_const ‖T‖).mono'
    (hg.aestronglyMeasurable.mul ((Table.measurable T).comp hf).aestronglyMeasurable)
    (.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Table.norm_eval_le T _) (abs_nonneg _)

def integrate (hf : Measurable f) (hg : Integrable g ν) : Map Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T => ∫ y, g y * T (f y) ∂ν
      map_add' := fun T U => by
        change (∫ y, g y * (T (f y) + U (f y)) ∂ν) = _
        simp only [mul_add]
        exact integral_add (integrable hf hg T) (integrable hf hg U)
      map_smul' := fun a T => by
        change (∫ y, g y * (a * T (f y)) ∂ν) = a * ∫ y, g y * T (f y) ∂ν
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun y => mul_left_comm _ _ _) }
    (∫ y, |g y| ∂ν) fun T => by
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (hg.abs.mul_const ‖T‖) (.of_forall fun y => ?_)
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Table.norm_eval_le T _) (abs_nonneg _)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    {T : (ι → ℝ) → Map Ω}

include hf hg in
theorem exchange (hT : AnalyticAt ℝ T 0) (c : ℝ) (μ : Dual ℝ (Separated.Quotient Z M)) :
    Integrable (fun y => g y * μ (sample Z M (fun z => T z (f y) * c))) ν ∧
    μ (sample Z M (fun z => ∫ y, g y * (T z (f y) * c) ∂ν)) =
      ∫ y, g y * μ (sample Z M (fun z => T z (f y) * c)) ∂ν := by
  obtain ⟨v,hv⟩ := sample_linear Z M hT μ
  have he (y) : μ (sample Z M (fun z => T z (f y) * c)) = v (f y) * c := by
    simp only [mul_comm _ c]
    exact hv (c • Table.eval (f y))
  have hp (w : Map Ω) : (∫ y, g y * (w (f y) * c) ∂ν) = c * integrate hf hg w := by
    change _ = c * ∫ y, g y * w (f y) ∂ν
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by ac_rfl)
  simp only [he]
  constructor
  · simp only [← mul_assoc]
    exact (integrable hf hg v).mul_const _
  simp only [hp]
  exact hv (c • integrate hf hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
