module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin

/-! # A single auxiliary magnetic leg at the second harmonic

The exchange takes place on the graph with the inner spins pinned.
Only the ordinary dipole in the denominator is moved back to the
graph before this identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open NonGaussian.Bridge (response_one)
open Thermal.Length.Weak (response_eq_fixed)
open Thermal.Length.Weak.Exterior (project same hard)
open Thermal.Length.Arrival (four_nonneg)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S : Finset V) (x v : V)

theorem response_le :
    response g 1 x v ≤ response (identify g (oneRoot S)) 1 (oneRoot S x) (oneRoot S v) := by
  rw [response_one,response_one]
  exact project g (oneRoot S) _ _ (fun _ => rfl)

theorem exchange :
    moment g S x * response g 1 x v ≤ 2 * (hard g S x v * fixed g x S) := by
  apply le_trans (mul_le_mul_of_nonneg_left (response_le g S x v) (four_nonneg ..))
  rw [← response_eq_fixed]
  exact same (identify g (oneRoot S)) 1 none (oneRoot S v) (oneRoot S x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
