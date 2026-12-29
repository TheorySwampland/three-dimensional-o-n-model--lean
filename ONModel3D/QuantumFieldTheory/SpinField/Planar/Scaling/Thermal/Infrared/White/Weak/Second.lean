module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Weak.Replica

/-! One second moment at the sampled annulus. The deterministic energy
comparison and the overlap identity apply to every underlying law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White

open Critical NonGaussian NonGaussian.Pairing MeasureTheory Filter
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White
open Length.Return (Active)
open Collision (State)

namespace Weak

open Stress.Fixed.Construction.Displacement.Report.White.Weak
open StatisticalMechanics.PhaseDiagram

variable {ν : State} {D T : ℝ} {r : ℕ}

theorem second (hν : Active ν) (hr : 1 ≤ r) (hD : 0 ≤ D)
    (h : (∑ x ∈ box (2*(3*r)), twoPoint ν x ^ 2) ≤
      D * (boxSum ν (2*(3*r)) ^ 2 / ((2*(3*r) : ℕ) : ℝ)^3))
    (ht : 2 * T^2 * Real.sqrt (4*D) ≤ 1/2) :
    Gaussian.second ν.toMeasure (signal ν T r) ≤ 2 := by
  let _ : Nonempty (Index r) := nonempty hr
  have hx := hν.boxSum_pos (2*(3*r))
  rw [second_eq]
  refine replica_exp (site r) (color r) hν
    (mul_nonneg (Real.sqrt_nonneg _) hx.le) (energy ν hr hD h) (by positivity) ?_
  rw [Stress.Fixed.Construction.Displacement.Report.White.amplitude, div_pow, Real.sq_sqrt hx.le]
  exact le_trans (le_of_eq (by field_simp)) ht

end Weak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White
end
