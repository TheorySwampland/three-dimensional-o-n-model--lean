module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! One or two independent free volumes expressed with the
actual angular weight of their internal bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState kernel kernel_nonneg kernel_support continuous_kernel)
open Stress.Fixed.Gap.Arm.Uncolored renaming spin → lattice
open Shift (Pair Test)

variable {Λ A B U V I O : Finset Site} {F : Pair}

def density (Λ : Finset Site) :=
  graphWeight (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi)

def total (Λ : Finset Site) := ∫ z, density Λ z ∂XY.product ↥Λ

theorem density_continuous (Λ : Finset Site) : Continuous (density Λ) :=
  continuous_graphWeight _ _ _

theorem total_positive (Λ : Finset Site) : 0 < total Λ :=
  total_pos (density_continuous Λ) (graphWeight_pos _ _ _)

theorem lattice_continuous (Λ : Finset Site) : Continuous (lattice Λ) :=
  (continuous_fill Λ (Stress.Fixed.exterior 0)).comp (XY.points ↥Λ).symm.continuous

theorem law (Λ : Finset Site) {f : SpinConfiguration 2 → ℝ} (hf : Continuous f) :
    (∫ σ, f σ ∂(XY.freeLaw betaChi Λ).toMeasure) =
      (∫ a, f (lattice Λ a) * density Λ a ∂XY.product ↥Λ) / total Λ := by
  rw [Thermal.Ring.Star.free_average betaChi_pos.le Λ hf, XY.angleAverage, XY.partition,
    total, density, Angle.freeGraph_eq Λ betaChi_pos.le]
  simp only [Function.comp_apply,Thermal.Ring.Endpoint.spin,
    Stress.Fixed.Construction.ContactGrid.aligned_exterior]
  rfl

theorem diagonal_law (Λ : Finset Site) (hf : Continuous F.uncurry) :
    (∫ σ, F σ σ ∂(XY.freeLaw betaChi Λ).toMeasure) =
      (∫ a, F (lattice Λ a) (lattice Λ a) * density Λ a ∂XY.product ↥Λ) / total Λ :=
  law Λ (hf.comp (continuous_id.prodMk continuous_id))

theorem product_law (Λ : Finset Site) (hf : Continuous F.uncurry) :
    let μ := XY.freeLaw betaChi Λ
    (∫ σ, ∫ τ, F σ τ ∂μ.toMeasure ∂μ.toMeasure) =
      (∫ a, ∫ b, F (lattice Λ a) (lattice Λ b) * (density Λ a * density Λ b)
        ∂XY.product ↥Λ ∂XY.product ↥Λ) / (total Λ)^2 := by
  intro μ
  have hc : Continuous fun σ => ∫ τ, F σ τ ∂μ.toMeasure := by
    simpa only [Measure.restrict_univ] using!
      continuous_parametric_integral_of_continuous (μ := μ.toMeasure) hf isCompact_univ
  refine (law Λ hc).trans ?_
  rw [sq,← div_div]
  refine congrArg (· / total Λ) ?_
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  have ha : Continuous (F (lattice Λ a)) := hf.comp (continuous_const.prodMk continuous_id)
  rw [law Λ ha, div_mul_eq_mul_div, ← integral_mul_const]
  refine congrArg (· / total Λ) ?_
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  rw [mul_right_comm,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
end
