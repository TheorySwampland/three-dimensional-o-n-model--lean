module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Packet

/-! Form a singleton of the actual parent expansion. The only
free sites used here are ordinary letters in the active region. -/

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

theorem Length.small (l : Length F u r δ) : r ≤ 1 :=
  l.spacing.trans_le (Slot.scale_le_one _ _)

theorem Length.lattice (l : Length F u r δ) : ∃ p : ℤ, r = F.period^p :=
  ⟨_,l.spacing.trans (Slot.scale_lattice _ _)⟩

include g in
theorem packet : Register.Cluster m H (child z i) :=
  (Register.mem_fiber.mp (child_mem g z i)).1

def raw :=
  Precision.Raise.raw g η (packet g z i).1 l.edge (disjoint z S i) l.small l.lattice
    (child_output z i).subset (covers z S i) d U

def old (pad : A) (K : Word A m → Law A) (a : A) :=
  ∑ x : Record A (packet g z i).1 (free z S i),
    (K (word (packet g z i).1 pad x z)).mass a • raw g l η z S i d U x

theorem old_cost (pad : A) (K : Word A m → Law A) :
    size (old g l η z S i d U pad K) ≤ size (raw g l η z S i d U) := by
  refine (sum_le_sum (s := univ) fun a _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  let k := K (word (packet g z i).1 pad x z)
  change ∑ a, ‖k.mass a • raw g l η z S i d U x‖ ≤ _
  simp only [norm_smul,Real.norm_of_nonneg (k.positive _).le]
  rw [← sum_mul,k.total,one_mul]

theorem old_sum (pad : A) (K : Word A m → Law A) :
    ∑ a, old g l η z S i d U pad K a = ∑ x, raw g l η z S i d U x := by
  unfold old
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_smul,Law.total,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
