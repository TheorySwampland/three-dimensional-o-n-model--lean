module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Blank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Rests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Terminal

/-! The empty terminal packet is the original frozen reading. Untested labels in the complement sum to the unit even for a signed retained term. -/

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
variable (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ) (f : Words A U → ℝ)


open Translation.Packet (empty_packet)
variable (R : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ)
    (z : Words A B → ℝ)
    (ht : Reading η o O T) (hr : Reading η o O R)
    (hw : ∑ a, W a = Report.vacuum F u η)

include ht hr hw

theorem empty_part (hf : ∀ x, f x = z (pull hB x)) :
    part g l η hB old d W T f (empty_packet H (available H U B)) =
      ∑ a, R (old a) * z a := by
  let ep := empty_packet H (available H U B)
  let i := active_room g (active_away ep)
  let j := ready g l hB ep
  let e := Support.point η (Support.unit F (v₀) r (Register.support ∅))
  let L (a : Words A B) := i.glue η (old a) e
  let V := vacant U B ∅
  let P (a : Words A B) (c : Fin V.card → A) :=
    T (j.glue η (L a) (Raise.idle g η l.small l.lattice W V c)) * z a
  have he : part g l η hB old d W T f ep = ∑ a, ∑ c, P a c := by
    refine Eq.trans ?_ (cut_sum hB P)
    refine sum_congr rfl fun x _ => ?_
    rw [hf,board,active_empty]
  refine he.trans (sum_congr rfl fun a _ => ?_)
  unfold P
  rw [← sum_mul]
  refine congrArg (· * z a) ?_
  let Y := j.restrictLeft η T
  have hY := j.restrict_left η T ht
  have he' : ∑ c, Raise.idle g η l.small l.lattice W V c =
      Support.point η (Support.unit F (r*u) r V) := idle_empty g l η W V hw
  unfold RoomFor.glue
  rw [← map_sum,← map_sum,← map_sum,he']
  exact i.drop η Y hY hr (old a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
