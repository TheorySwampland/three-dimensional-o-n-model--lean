module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig
import Mathlib.MeasureTheory.Integral.Prod

/-! # One-replica expectation and the pair law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Dipole (corr)

def mean (ν : Thermal.Bond.State) (f : Angle) : ℝ :=
  ∫ σ, f (XY.points Site σ) ∂ν.toMeasure

theorem integrable_angle (ν : Thermal.Bond.State) (f : Angle) :
    Integrable (fun σ => f (XY.points Site σ)) ν.toMeasure :=
  Integrable.of_bound (f.continuous.comp (XY.points Site).continuous).aestronglyMeasurable
    ‖f‖ (.of_forall fun _ => f.norm_coe_le_norm _)

/-- Expectation as a bounded functional of the angular test. -/
def scalar (ν : Thermal.Bond.State) : Angle →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := mean ν
       map_add' := fun f g => integral_add (integrable_angle ν f) (integrable_angle ν g)
       map_smul' := fun c f => integral_smul (μ := ν.toMeasure) c
         (fun σ => f (XY.points Site σ)) } : Angle →ₗ[ℝ] ℝ)
    1 (fun f => by
      change ‖mean ν f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      unfold mean
      simpa using norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
        (f := fun σ => f (XY.points Site σ)) (C := ‖f‖) (.of_forall fun _ => f.norm_coe_le_norm _))

theorem scalar_apply (ν : Thermal.Bond.State) (f : Angle) :
    scalar ν f = mean ν f := rfl

theorem mean_test (ν : Thermal.Bond.State) (p : XY.Charge Site) :
    mean ν (test p) = corr ν p := by
  simp only [mean,test_apply]
  rfl

theorem mean_tensor (ν : Thermal.Bond.State) (f g : Angle) :
    average ν (tensor f g) = mean ν f * mean ν g :=
  integral_prod_mul (μ := ν.toMeasure) (ν := ν.toMeasure)
    (fun σ => f (XY.points Site σ)) (fun σ => g (XY.points Site σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
