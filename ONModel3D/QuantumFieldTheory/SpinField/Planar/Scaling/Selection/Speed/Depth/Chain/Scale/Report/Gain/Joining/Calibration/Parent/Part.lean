module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Raw

/-! Bare parent costs depend on the fixed lattice, not the parent site. -/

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

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ q : ℝ}
    {m n : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Slot.Mass F u)

def part (q : ℝ) (x : Bundle.Pair F u r) :=
  Precision.Raise.part g η q x (packet g z i) (child_output z i)

theorem part_bound (x : Bundle.Pair F u r) {Z : ℝ} (hq : 1 ≤ q) (hx : ‖x‖ ≤ Z) :
    ‖part g η z i q x‖ ≤ Cluster.overhead F η n m * Z := by
  have h := Precision.Raise.part_bound g η x (packet g z i) (child_output z i) hq hx
  simpa only [part,Cluster.price,Register.size,child,card_singleton,sum_singleton,pow_one,
    Nat.sub_self,pow_zero,inv_one,mul_one] using h

theorem parts_bound (x : Bundle.Pair F u r) {Z : ℝ} (hq : 1 ≤ q) (hx : ‖x‖ ≤ Z) :
    ‖∑ i, part g η z i q x‖ ≤
      (Fintype.card (Grid m):ℝ) * Cluster.overhead F η n m * Z := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => part_bound g η z i x hq hx).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
