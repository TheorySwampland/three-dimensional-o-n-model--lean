module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Uniform

/-! A uniform scalar budget controls every actual row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Register (Packet support output)
open Cluster (child child_mem child_output Scheme)
open Support (Space)
open Precision.Raise (Record word)
open Precision.Activity (size)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical
open Precision.Raise (shrinkCost)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r K : ℝ}
    {m n : ℕ} {η : Wide} {S : Finset (Grid m)} {U : A → Slot.Mass F u}

theorem rate_bound (hr : 0 < r) (hu : size U ≤ K) (i : Grid m) :
    charge F η r S i U ≤ rate F η r S i K := by
  have hw := Letter.Period.Magnetic.Report.mesh_pos m
  have hx : 0 ≤ size U := sum_nonneg fun _ _ => norm_nonneg _
  unfold charge rate shrinkCost
  gcongr

theorem fee_bound (hr : 0 < r) (hu : size U ≤ K) :
    fee F η r S U n ≤ ceiling F η r S K n := by
  refine le_trans ?_ (le_max_right _ _)
  unfold fee
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => rate_bound hr hu i) zero_le_two) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
