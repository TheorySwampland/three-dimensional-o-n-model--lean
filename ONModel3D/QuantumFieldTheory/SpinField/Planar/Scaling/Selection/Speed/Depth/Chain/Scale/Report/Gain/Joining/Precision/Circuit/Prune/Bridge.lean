module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Project

/-! Keep the same complete outer board while removing all retained coordinates invisible to the prescribed parent test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (V : Finset Site) (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
open Network Network.Flow
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Exterior (Reading Separation)
variable {κ : Type} {F : Frame κ} {n : ℕ} {u r δ : ℝ} {o : F.Tables}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (prior : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    [Fintype C] (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
local notation "v₀" => r*(1/2+δ)
variable (η : Wide)
    (w : Finset Site → ℝ)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hw : ∑ a, W a = Report.vacuum F u η)

local notation "E₀" => Transmit.state s hp v g l prior d W η J
local notation "F₀" => state s hp v hI g l prior d W η J
local notation "Y₁" => Roster.rest (retained J Z p v) (fun _ : Unit => place J Z I p v)
local notation "Z₁" => Finset.image Action.Port.letter Y₁
variable (hP : ∀ y ∈ A, Parent.Central J (P y)) (hK : Parent.Central J K)
local notation "R₁" => Transmit.resize s hp v g l prior d W pad P K η J
local notation "S₁" => resize s hp v hI g l prior d W pad P K η J
variable (f : Words C Z → Words C A → ℝ) (hf : ∀ z, Reads V (f z))
    {Q : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}
    (hQ : Reading η o Placement.empty Q)

include hi hw hP hK hf hQ in
theorem packet_project (hd : D ∈ packets H (available H A M₀)) :
    (∑ x : Words C R₀, Board.part g l η (s.next hp) (R₁ x w) d' W Q
        (f (Roster.pull subset_union_left x)) hd) =
      ∑ y : Words C (place J Z (target m M p ∩ V) p v), Board.part g l η (s.next hp) (resize s hp v inter_subset_left g l prior d W pad P K η J y w) d' W Q
        (f (Roster.pull subset_union_left y)) hd := by
  rw [evaluate g l d' W pad η (s.next hp) hd (fun x => R₁ x w)
      (fun x => f (Roster.pull subset_union_left x)) Q,
    evaluate g l d' W pad η (s.next hp) hd (fun y => resize s hp v inter_subset_left g l prior d W pad P K η J y w)
      (fun y => f (Roster.pull subset_union_left y)) Q]
  refine sum_congr rfl fun e _ => ?_
  have hf' : ∀ z, Reads (target m M p ∩ V) (fun a => f z (outer pad (s.next hp) hd e a)) :=
    fun z a b h => hf z _ _ (same_outer pad (s.next hp) hd e h)
  exact evaluated_eq g l d' W η (s.next hp) hd e hQ hi
    (project s hp v inter_subset_left g l prior d W pad P K η w hi hw hP hK _ hf')

include hi hw hP hK hf hQ in
theorem read_project :
    (∑ x : Words C R₀, Board.read g l η (s.next hp) (R₁ x w) d' W Q
        (f (Roster.pull subset_union_left x))) =
      ∑ y : Words C (place J Z (target m M p ∩ V) p v), Board.read g l η (s.next hp) (resize s hp v inter_subset_left g l prior d W pad P K η J y w) d' W Q
        (f (Roster.pull subset_union_left y)) := by
  unfold Board.read
  rw [sum_comm]
  refine Eq.trans ?_ sum_comm
  exact sum_congr rfl fun D _ =>
    packet_project V s hp v g l prior d d' W pad P K η w hi hw hP hK f hf hQ D.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
