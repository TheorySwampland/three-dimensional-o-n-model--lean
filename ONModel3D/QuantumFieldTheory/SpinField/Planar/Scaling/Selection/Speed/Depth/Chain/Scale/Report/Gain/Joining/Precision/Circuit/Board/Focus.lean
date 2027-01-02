module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Idle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Read

/-! Compare a complete layer while leaving the retained signed measure fixed and replacing all active and ordinary slots. -/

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
open Function (update)
open Exterior (Separate)
variable (η : Wide) (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words A B → Space F (r*(1/2+δ)) r B)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)
    {T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    (hT : Reading η o O T) (hO : Separation F (r*(1/2+δ)) r U O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "D₀" => (And.right (mem_packets.mp hd))
local notation "Z₀" => vacant U B D
local notation "Y₀" => Cluster.site (And.right (mem_packets.mp hd))

def focus (V : Space F (v₀) r B)
    (d : ∀ i, Space F (v₀) r (Y₀ i))
    (W : ∀ j, Space F (r*u) r {position Z₀ j}) : Space F (v₀) r U :=
  (ready g l hB hd).glue η
    ((active_room g (active_away hd)).glue η V
      ((Raise.occupied g D₀).product η g.protect (g.room.trans_lt g.small) d))
    ((line g Z₀).product η g.protect (narrow_lt g) W)

omit [Fintype A] in
theorem board_eq (x : Words A U) :
    board g l η hB hd old d W x =
      focus g l η hB hd (old (Roster.pull hB x))
        (fun i => d (Y₀ i) (touches hd x i))
        (fun j => Ordinary.plate g l (position Z₀ j) η (W (rests B D x j))) := by
  rw [board,idle_eq g l]
  rfl

include hi in
theorem focus_congr (V : Space F (v₀) r B)
    {d d' : ∀ i, Space F (v₀) r (Y₀ i)}
    {W W' : ∀ j, Space F (r*u) r {position Z₀ j}}
    (ha : ∀ i, EqualAt η o (d i) (d' i))
    (hb : ∀ j, EqualAt η o (W j) (W' j)) :
    EqualAt η o (focus g l η hB hd V d W) (focus g l η hB hd V d' W') :=
  (ready g l hB hd).congr g.protect hi
    ((active_room g (active_away hd)).right_eq g.protect hi V
      ((neutral_occupied g D₀).replace g.protect (g.room.trans_lt g.small) hi ha))
    ((neutral_line g Z₀).replace g.protect (narrow_lt g) hi hb)

def viewed (A₀ : Entries A F (v₀) r)
    (P : ∀ y, A → Space F (r*u) r {y}) (x : Words A U) :=
  focus g l η hB hd (old (Roster.pull hB x))
    (fun i => A₀ (Y₀ i) (touches hd x i))
    (fun j => P (position Z₀ j) (rests B D x j))

include hi hT hO in
omit [Fintype A] in
theorem replace (x : Words A U) (A₀ : Entries A F (v₀) r)
    (P : ∀ y, A → Space F (r*u) r {y})
    (ha : ∀ X ∈ labels H U, ∀ a, EqualAt η o (d X a) (A₀ X a))
    (hb : ∀ y ∈ U, ∀ a, EqualAt η o (Ordinary.plate g l y η (W a)) (P y a)) :
    T (board g l η hB hd old d W x) =
    T (viewed g l η hB hd old A₀ P x) := by
  rw [board_eq]
  refine focus_congr g l η hB hd hi _ ?_ ?_ O T hO hT
  · intro i
    exact ha _ (mem_filter.mp ((mem_packets.mp hd).1 (((mem_packets.mp hd).2.enumerate i).property))).1 _
  intro i
  exact hb _ (mem_sdiff.mp (((Z₀).equivFin.symm i).property)).1 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
