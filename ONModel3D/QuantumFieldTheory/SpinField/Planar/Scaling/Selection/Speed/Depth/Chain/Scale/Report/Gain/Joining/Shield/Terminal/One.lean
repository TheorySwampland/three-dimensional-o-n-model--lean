module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Empty

/-! With no retained locations the distinguished summand of the pressure equals the prescribed vacuum value exactly. -/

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


open Translation.Packet (empty_packet)
variable (η : Wide) (d : Entries A F (r*(1/2+δ)) r)
    (W : A → Mass F u) (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ)
    (ht : Reading η o O T) (hw : ∑ a, W a = Report.vacuum F u η)

def start (A : Type) (F : Frame κ) (v r : ℝ) (η : Wide) :
    Words A ∅ → Space F v r ∅ :=
  fun _ => Support.point η (Support.unit F v r ∅)

include ht hw in
theorem empty_value :
    part g l η (empty_subset U) (start A F (v₀) r η) d W T (fun _ => 1)
      (empty_packet H (available H U ∅)) = Flow.value F.cost F.period_pos o η.width O := by
  let ep := empty_packet H (available H U ∅)
  let i := active_room g (active_away ep)
  let j := ready g l (empty_subset U) ep
  let R := i.restrictLeft η (j.restrictLeft η T)
  have hR : Reading η o O R :=
    i.restrict_left η _ (j.restrict_left η T ht)
  rw [empty_part g l η (empty_subset U) (start A F (v₀) r η) d W T (fun _ => 1)
    R (fun _ => 1) ht hR hw (fun _ => rfl)]
  let _ : Unique (Words A ∅) :=
    ⟨⟨fun x => (notMem_empty _ x.property).elim⟩,
      fun _ => funext fun x => (notMem_empty _ x.property).elim⟩
  rw [Fintype.sum_unique,mul_one,start,hR.point]
  exact congrArg (Flow.value F.cost F.period_pos o η.width) (Seed.Append.join_unit O)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
