module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Square.Definition
import Mathlib.MeasureTheory.Integral.Prod

/-! # Averaging a two-replica reading

The two samples use the original probability law. Evaluation is
bounded by the uniform norm, so it commutes with the parameter
integration of a product of two continuous readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral

theorem integrable_reading (ν : Thermal.Bond.State) (F : Replica.Reading Site) :
    Integrable (fun z => F (XY.points Site z.1, XY.points Site z.2))
      (ν.toMeasure.prod ν.toMeasure) := by
  have h := F.continuous.comp ((XY.points Site).continuous.prodMap (XY.points Site).continuous)
  exact Integrable.of_bound h.aestronglyMeasurable ‖F‖
    (.of_forall fun _ => F.norm_coe_le_norm _)

/-- Expectation against the product of the two copies. -/
def evaluation (ν : Thermal.Bond.State) : Replica.Reading Site →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := average ν
       map_add' := fun F G => integral_add (integrable_reading ν F) (integrable_reading ν G)
       map_smul' := fun c F => integral_smul (μ := ν.toMeasure.prod ν.toMeasure) c
         (fun z => F (XY.points Site z.1, XY.points Site z.2)) } : Replica.Reading Site →ₗ[ℝ] ℝ)
    1 (fun F => by
      change ‖average ν F‖ ≤ 1 * ‖F‖
      rw [one_mul]
      unfold average
      simpa using norm_integral_le_of_norm_le_const
        (μ := ν.toMeasure.prod ν.toMeasure)
        (f := fun z => F (XY.points Site z.1, XY.points Site z.2))
        (C := ‖F‖) (.of_forall fun _ => F.norm_coe_le_norm _))

theorem evaluation_apply (ν : Thermal.Bond.State) (F : Replica.Reading Site) :
    evaluation ν F = average ν F := rfl

theorem average_product {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ρ : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (ν : Thermal.Bond.State) {F : X → Replica.Reading Site} {G : Y → Replica.Reading Site}
    (hF : Integrable F μ) (hG : Integrable G ρ) :
    average ν ((∫ x, F x ∂μ) * (∫ y, G y ∂ρ)) =
      ∫ z, average ν (F z.1 * G z.2) ∂μ.prod ρ := by
  simp_rw [← evaluation_apply]
  rw [(evaluation ν).integral_comp_comm (hF.mul_prod hG)]
  apply congrArg (evaluation ν)
  ext θ
  rw [ContinuousMap.mul_apply, ContinuousMap.integral_apply hF, ContinuousMap.integral_apply hG,
    ContinuousMap.integral_apply (hF.mul_prod hG)]
  exact (integral_prod_mul (fun x => F x θ) (fun y => G y θ)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
