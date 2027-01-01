module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Physical

/-! Use one joint reading of the previous retained term, the new packet and all remaining letters. The original common denominator is external to this finite sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

open Roster (Words pull)
open Raise (Touched)

variable (η : Wide) (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words A B → Space F (r*(1/2+δ)) r B)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)

def touches (x : Words A U) : Touched A (mem_packets.mp hd).2 :=
  fun i z => x ⟨z.val,active_inside hd
    (Register.subset_support ((mem_packets.mp hd).2.enumerate i).property z.property)⟩

def rests (B : Finset Site) (D : Finset (Finset Site)) (x : Words A U) :
    Fin (vacant U B D).card → A :=
  fun i => x ⟨_,(mem_sdiff.mp ((vacant U B D).equivFin.symm i).property).1⟩

def board (x : Words A U) : Space F (v₀) r U :=
  (ready g l hB hd).glue η
    ((active_room g (active_away hd)).glue η (old (pull hB x))
      (Raise.active g η (mem_packets.mp hd).2 d (touches hd x)))
    (Raise.idle g η l.small l.lattice W (vacant U B D) (rests B D x))

variable (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ) (f : Words A U → ℝ)

def part (hd : D ∈ packets H (available H U B)) :=
  ∑ x : Words A U, T (board g l η hB hd old d W x) * f x

def read :=
  ∑ D : ↥(packets H (available H U B)), part g l η hB old d W T f D.property

omit [Fintype A] in
theorem board_bound (x : Words A U) :
    ‖board g l η hB hd old d W x‖ ≤
      (‖old (pull hB x)‖ * ‖Raise.active g η (mem_packets.mp hd).2 d (touches hd x)‖) *
      ‖Raise.idle g η l.small l.lattice W (vacant U B D) (rests B D x)‖ :=
  ((ready g l hB hd).bound η _ _).trans (mul_le_mul_of_nonneg_right
    ((active_room g (active_away hd)).bound η _ _) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
