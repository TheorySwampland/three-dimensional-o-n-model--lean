module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Layer
import Mathlib.Tactic.Positivity

/-! Sum the control of the individual derivatives at a fixed root and
then take the supremum over roots. No total volume enters the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => Body n ha W
local notation "X" => (Cell n → U)
local notation "read" => Record.coordinate (ha := ha) (G := W)
local notation "S" => active n A ha

namespace Summation

variable (h : Summation ha ξ₀) (hn : 0 < n)

include h hn

theorem body (x : V) (hb : 0 ≤ B) (hx : ∀ i ∈ S, ‖(read) i x‖ ≤ ξ₀^i.card * B) :
    ‖x‖ ≤ B := by
  refine ((canvas n ha).family ℝ (fun _ => W)).bound x B hb fun a => ?_
  let _ : DecidableEq (Cell n) := fun _ _ => Classical.propDecidable _
  refine (sum_le_sum (fun i hi => hx i (mem_filter.mp hi).1)).trans ?_
  rw [← sum_mul]
  refine mul_le_of_le_one_left hb (le_trans (le_of_eq ?_) (h.2 _ hn a))
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp

theorem linear (L : X →L[ℝ] V) (hb : 0 ≤ B)
    (hl : ∀ i ∈ S, ‖((read) i).comp L‖ ≤ ξ₀^i.card * B) : ‖L‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x =>
    h.body hn _ (mul_nonneg hb (norm_nonneg _)) fun i hi => ?_
  rw [← mul_assoc]
  exact (((read) i).comp L).le_of_opNorm_le (hl i hi) x

end Summation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
