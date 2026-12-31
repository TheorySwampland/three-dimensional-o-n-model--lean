module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Time.Physical
import Mathlib.Tactic.Ring

/-! The three costs of the physical density are bounded by
one fixed constant times the inverse eleventh power of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Root (nearest shiftedCell measurableSet_shiftedCell measurable_nearest)
open Mesh.Root.Pulse.Cell (shifted_integral shifted_iff)
open scoped Topology ContDiff Convolution

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
variable {a b : Spacing} {x : Point 2}

open Selection.Observation.Estimate.Discrete.Common
variable {ρ : ℝ}

def densityPrice :=
  SchwartzMap.seminorm ℝ 0 0 referenceKernel +
    (SchwartzMap.seminorm ℝ 0 8 referenceKernel + SchwartzMap.seminorm ℝ 0 7 referenceKernel)

theorem densityPrice_nonneg : 0 ≤ densityPrice :=
  add_nonneg (apply_nonneg _ _) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

theorem density_price (hρ : 0 < ρ) (hu : ρ ≤ 1) (hq : ratio a n ≤ 1)
    (hx : ρ + ‖x-halfStep a‖ ≤ ratio a n / 16384) (i : Fin 3) :
    windowCost i (density hρ a n x) ≤ ρ⁻¹^11 * densityPrice := by
  let f := density hρ a n x
  have hb {j : ℕ} (hj : j ≤ 8) :
      SchwartzMap.seminorm ℝ 0 j f ≤ ρ⁻¹^11 * SchwartzMap.seminorm ℝ 0 j referenceKernel := by
    refine SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg
      (by positivity) (apply_nonneg _ _)) fun y => ?_
    rw [pow_zero,one_mul]
    exact density_bound hρ hu hq x hj y
  have hd : SchwartzMap.seminorm ℝ 0 7 (axisDerivative i f) ≤
      ρ⁻¹^11 * SchwartzMap.seminorm ℝ 0 8 referenceKernel := by
    refine SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg
      (by positivity) (apply_nonneg _ _)) fun y => ?_
    rw [pow_zero,one_mul]
    exact (Stokes.axis_bound f i 7 y).trans (density_bound hρ hu hq x (by decide) y)
  rw [windowCost,densityPrice,mul_add,mul_add]
  exact add_le_add ((mass_bound (near_density hρ hx)).trans (hb (by decide)))
    (add_le_add hd (hb (by decide)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
